-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Positivity

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

abbrev Coeff := lp (fun _ : ℕ => ℂ) 2

lemma coeff_sq (v : Coeff) : ‖v‖^2 = ∑' i, ‖v i‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v

section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The holes of a contraction, represented by a bounded map on the
input Hilbert space. This keeps all later estimates quadratic. -/
theorem exists_holes (A : H →L[ℂ] E) (ha : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ∃ D : H →L[ℂ] H, ∀ x, ‖D x‖^2 = ‖x‖^2 - ‖A x‖^2 := by
  let T : H →L[ℂ] H := 1 - A.adjoint.comp A
  have ht (x : H) : RCLike.re ⟪x,T x⟫_ℂ = ‖x‖^2 - ‖A x‖^2 := by
    change RCLike.re ⟪x,x - A.adjoint (A x)⟫_ℂ = _
    rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right,map_sub,
      inner_self_eq_norm_sq,inner_self_eq_norm_sq]
  have hp : 0 ≤ T := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ⟨?_,fun x => ?_⟩
    · intro x y
      change ⟪x - A.adjoint (A x),y⟫_ℂ = ⟪x,y - A.adjoint (A y)⟫_ℂ
      rw [inner_sub_left,inner_sub_right,
        ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
    · change 0 ≤ RCLike.re ⟪T x,x⟫_ℂ
      rw [inner_re_symm,ht]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (ha x) _)
  let D := CFC.sqrt T
  have hd := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)
  have he : D * D = T := CFC.sqrt_mul_sqrt_self _ hp
  refine ⟨D,fun x => ?_⟩
  rw [← ht, ← he, mul_apply_eq_comp, ← hd.inner_left_eq_inner_right,
    inner_self_eq_norm_sq]

end

variable {d : Dim} {u : Orbitals d}

def orb (h : u.IsState) (i : ℕ) : Wave d :=
  (show MemLp (u.G i) 2 volume from (h.h1 i).1).toLp _

lemma orb_pair (h : u.IsState) (i : ℕ) (v : Wave d) :
    ⟪orb h i,v⟫_ℂ = ∫ x, ⟪u.G i x,v x⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(show MemLp (u.G i) 2 volume from (h.h1 i).1).coeFn_toLp] with x hx
  simp only [orb,hx]

lemma gram_orb (h : u.IsState) {i k : ℕ} (hi : 0 < u.ν i) (hk : 0 < u.ν k) :
    ⟪orb h i,orb h k⟫_ℂ = if i = k then 1 else 0 := by
  rw [orb_pair, ← h.gram i k hi hk]
  apply integral_congr_ae
  filter_upwards [(show MemLp (u.G k) 2 volume from (h.h1 k).1).coeFn_toLp] with x hx
  simp only [orb,hx]

def observe (h : u.IsState) (v : Wave d) (i : ℕ) :=
  (Real.sqrt (u.ν i) : ℂ) * ⟪orb h i,v⟫_ℂ

lemma observe_sq (h : u.IsState) (v : Wave d) (i : ℕ) :
    ‖observe h v i‖^2 = u.ν i * ‖⟪orb h i,v⟫_ℂ‖^2 := by
  rw [observe,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (h.weights i).1]

lemma observe_mem (h : u.IsState) (v : Wave d) : Memℓp (observe h v) 2 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,observe_sq]
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (h.weights i).1 (sq_nonneg _))
    (fun i => ?_) (h.mass_sum.mul_right (‖v‖^2))
  rcases (h.weights i).1.eq_or_lt with hi|hi
  · rw [← hi,zero_mul,zero_mul]
  have hn : ‖orb h i‖ = 1 := by
    have he := gram_orb h hi hi
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow] at he
    have hsq : ‖orb h i‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using he)
    nlinarith [norm_nonneg (orb h i)]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) hi.le
  simpa only [hn,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (orb h i) v

def analyzeₗ (h : u.IsState) : Wave d →ₗ[ℂ] Coeff where
  toFun v := ⟨observe h v,observe_mem h v⟩
  map_add' v w := by
    apply lp.ext
    funext i
    change observe h (v+w) i = observe h v i + observe h w i
    rw [observe,observe,observe,inner_add_right,mul_add]
  map_smul' c v := by
    apply lp.ext
    funext i
    change observe h (c • v) i = c * observe h v i
    rw [observe,observe,inner_smul_right,mul_left_comm]

lemma analyze_bound (h : u.IsState) (v : Wave d) : ‖analyzeₗ h v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),coeff_sq]
  change (∑' i, ‖observe h v i‖^2) ≤ _
  simp_rw [observe_sq]
  refine h.sum_bound (sq_nonneg _) (fun _ => sq_nonneg _) fun S hs => ?_
  let r := fun i : Fin S.card => (S.equivFin.symm i).val
  have hr : Function.Injective r := fun _ _ he => S.equivFin.symm.injective (Subtype.ext he)
  have ho : Orthonormal ℂ (fun i => orb h (r i)) := by
    rw [orthonormal_iff_ite]
    intro i k
    have hp (l) := hs _ (S.equivFin.symm l).property
    simp only [gram_orb h (hp i) (hp k),r,hr.eq_iff]
  exact ho.sum_inner_products_le (x := v) (s := Finset.univ)

def analyze (h : u.IsState) : Wave d →L[ℂ] Coeff :=
  (analyzeₗ h).mkContinuous 1 fun v => (analyze_bound h v).trans_eq (one_mul _).symm

lemma analyze_apply (h : u.IsState) (v : Wave d) (i : ℕ) :
    analyze h v i = (Real.sqrt (u.ν i) : ℂ) * ⟪orb h i,v⟫_ℂ := rfl

lemma analyze_sq (h : u.IsState) (v : Wave d) : ‖analyze h v‖^2 = u.gammaForm v := by
  rw [coeff_sq]
  exact tsum_congr fun i => (observe_sq h v i).trans (by rw [orb_pair])

def response (h : u.IsState) : Wave d →L[ℂ] Coeff :=
  (analyze h).comp (Lp.fourierTransformₗᵢ (Space d) Spinor).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma response_bound (h : u.IsState) (v : Wave d) : ‖response h v‖ ≤ ‖v‖ :=
  (analyze_bound h (𝓕⁻ v)).trans_eq ((Lp.fourierTransformₗᵢ (Space d) Spinor).symm.norm_map v)

lemma response_apply (h : u.IsState) (v : Wave d) (i : ℕ) :
    response h v i = (Real.sqrt (u.ν i) : ℂ) * ⟪hat h i,v⟫_ℂ := by
  change analyze h (𝓕⁻ v) i = _
  rw [analyze_apply, ← Lp.inner_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  rfl

def holes (h : u.IsState) := (exists_holes _ (response_bound h)).choose

lemma holes_sq (h : u.IsState) (v : Wave d) :
    ‖holes h v‖^2 = ‖v‖^2 - ‖response h v‖^2 :=
  (exists_holes _ (response_bound h)).choose_spec v

lemma holes_bound (h : u.IsState) (v : Wave d) : ‖holes h v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),holes_sq]
  exact sub_le_self _ (sq_nonneg _)

end Rigidity
end RoundDrop
