-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsSplit
public import HubbardRegion.Discrete.Result

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {j m : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor}

def vector (K : Kernel V) (f : V → Spinor) (x : ↥K.sites × Fin 2) := f x.1.val x.2

lemma orthogonal (h : Resolution K p u) (i k : Fin m) :
    (∑ x, conj (vector K (u i) x) * vector K (u k) x) = if i = k then 1 else 0 := by
  classical
  rw [Fintype.sum_prod_type,← h.ortho]
  conv_rhs => rw [← Finset.sum_coe_sort]
  simp only [vector,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    Pi.star_apply,Complex.star_def,mul_comm]

lemma eigenvector (h : Resolution K p u) (k : Fin m) :
    restricted K *ᵥ vector K (u k) = (p k : ℂ) • vector K (u k) := by
  classical
  funext x
  have h' (y) : restricted K x y =
      ∑ i, (p i : ℂ) * vector K (u i) x * conj (vector K (u i) y) :=
    h.kernel _ _ _ _
  simp only [Matrix.mulVec,dotProduct,h',Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  simp_rw [← Finset.mul_sum,orthogonal h]
  simp

lemma impurity_eq (h : Resolution K p u) :
    impurity K = ∑ i, p i * (1-p i) := by
  classical
  have hdiag (x) : (restricted K * restricted K) x x =
      ∑ i, (p i : ℂ)^2 * (conj (vector K (u i) x) * vector K (u i) x) := by
    have h' (y) : restricted K y x =
        ∑ i, (p i : ℂ) * vector K (u i) y * conj (vector K (u i) x) :=
      h.kernel _ _ _ _
    rw [Matrix.mul_apply]
    simp only [h',Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := congrFun (eigenvector h i) x
    change (∑ y, restricted K x y * vector K (u i) y) = (p i : ℂ) * vector K (u i) x at he
    calc
      _ = (∑ y, restricted K x y * vector K (u i) y) *
          ((p i : ℂ) * conj (vector K (u i) x)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [he]; ring
  have hsq : (restricted K * restricted K).trace = ∑ i, (p i : ℂ)^2 := by
    simp only [Matrix.trace,Matrix.diag_apply,hdiag]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,orthogonal h]
  rw [impurity,Matrix.trace_sub,Complex.sub_re,← count_trace,h.count,hsq,Complex.re_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  ring

/-- The selected projection has an exact occupation in the measured
one-particle matrix. Its orbitals vanish off the measured set. -/
structure Frame (K : Kernel V) (j : ℕ) where
  f : Fin j → V → Spinor
  family : Family K f
  ν : Fin j → ℝ
  range : ∀ i, ν i ∈ Set.Icc (0:ℝ) 1
  eigen : ∀ i, restricted K *ᵥ vector K (f i) = (ν i : ℂ) • vector K (f i)

def Frame.loss (F : Frame K j) := ∑ i, (1-F.ν i)

lemma Frame.nonneg (F : Frame K j) : 0 ≤ F.loss :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (F.range i).2

variable [AddCommGroup V] {X : Type} [AddCommGroup X] [MeasurableSpace X]
  {D : Geometry d X} {R : ℝ} {loc : X → V} {e : Fin d.toNat → V}
  {a δ T b : ℝ}

/-- Select orbitals with an occupation penalty as well as the spatial
penalty used in Lemma 5.1. The trace defect pays the occupation charge. -/
lemma choose_frame (h : Mesh D R loc e) (hk : AdmissibleKernel K)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hδ : δ ∈ Set.Ico (0:ℝ) 1) (hj : (j:ℝ) - δ ≤ particleCount K)
    (B : Set X) (N S : ℕ) :
    ∃ F : Frame K j,
      (1-δ) * (orbitSum (d := d) K a F.f R N S e +
        T * outside D B (fun i => scaled d R loc (F.f i)) + b*F.loss) ≤
      R^2 * differenceForm d K a N S e + T * (∫ x in B, dens d K R loc x ∂D.vol) +
        b * impurity K := by
  obtain ⟨m,p,u,hr⟩ := resolve hk
  let w := charge D R loc B T
  have hw (z : V) : 0 ≤ w z := by
    have hh := h.pos
    unfold w charge
    positivity
  let E := fun i => R^2 * costOrbital (d := d) K a (u i) N S e + penalty K w (u i) +
    b * (1-p i)
  have hp (i) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨(hr.weights i).1.le,(hr.weights i).2⟩
  have hn (i) : 0 ≤ E i :=
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (costOrbital_nonneg K ha _ N S e))
      (penalty_nonneg K hw _)) (mul_nonneg hb (sub_nonneg.mpr (hp i).2))
  rw [hr.count] at hj
  obtain ⟨k,_,hc⟩ := Pieces.select_slots p E hp hn δ hδ hj
  let F : Frame K j := ⟨u ∘ k,hr.reindex k,p ∘ k,fun i => hp _,fun i => eigenvector hr _⟩
  refine ⟨F,?_⟩
  rw [← h.total_charge hk,← h.family_charge F.family,hr.budget hk,impurity_eq hr,
    Finset.mul_sum,← Finset.sum_add_distrib]
  unfold Frame.loss orbitSum penaltySum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact hc.trans_eq (Finset.sum_congr rfl fun i _ => by unfold E w; ring)

end RoundDrop.Positions
