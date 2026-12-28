-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceInputs

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Cap
variable {w : ℝ} {n : ℕ}

def position (w : ℝ) (i : Fin n) : ℝ := (10/w) * i.val

def pole (w : ℝ) (p : Fin n × Fin n) : Direction :=
  WithLp.toLp 2 ![position w p.1,position w p.2,
    Real.sqrt (1 - position w p.1 ^ 2 - position w p.2 ^ 2)]

lemma unit (hw : 1 ≤ w) (p : Fin (⌊w/20⌋₊+1) × Fin (⌊w/20⌋₊+1)) : ‖pole w p‖ = 1 := by
  have hp : 0 < w := by linarith
  have hb (i : Fin (⌊w/20⌋₊+1)) : position w i ^ 2 ≤ (1/2:ℝ)^2 := by
    have hi : (i.val:ℝ) ≤ w/20 := (Nat.cast_le.mpr
      (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity))
    unfold position
    apply pow_le_pow_left₀ (by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  have hs : 0 ≤ 1 - position w p.1 ^ 2 - position w p.2 ^ 2 := by
    linarith [hb p.1,hb p.2]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp [pole,Real.sq_sqrt hs]

lemma separate (hw : 1 ≤ w) {i j : Fin n} (h : |position w i - position w j| ≤ 8/w) : i = j := by
  have hp : 0 < w := by linarith
  unfold position at h
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 10/w),div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hp] at h
  rcases lt_trichotomy i.val j.val with ht|ht|ht
  · have hh : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast ht
    linarith [neg_le_abs ((i.val:ℝ) - j.val)]
  · exact Fin.ext ht
  have hh : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast ht
  linarith [le_abs_self ((i.val:ℝ) - j.val)]

lemma disjoint (hw : 1 ≤ w) (z : Direction) {p q : Fin n × Fin n}
    (hp : ‖z + pole w p‖ ≤ 4/w) (hq : ‖z + pole w q‖ ≤ 4/w) : p = q := by
  have he : ‖pole w p - pole w q‖ ≤ 8/w := by
    rw [show pole w p - pole w q = (z+pole w p)-(z+pole w q) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hp hq).trans_eq (by ring))
  have h (a : Fin 3) := (PiLp.norm_apply_le (pole w p - pole w q) a).trans he
  simp only [PiLp.sub_apply,Real.norm_eq_abs] at h
  exact Prod.ext (separate hw (h 0)) (separate hw (h 1))

end Cap

/-- A separated finite family on the upper hemisphere gives the
exceptional measure bound by summing disjoint inverse images. -/
theorem direction_choice (d : Dim) : Splice.Choice d := by
  refine ⟨400,by norm_num,fun w hw A ha hv m hm => ?_⟩
  let n := ⌊w/20⌋₊+1
  let D (p : Fin n × Fin n) := {x ∈ A | ‖m x + Cap.pole w p‖ ≤ 4/w}
  have hD (p) : D p ⊆ A := fun _ h => h.1
  have hd : Pairwise (fun p q => Disjoint (D p) (D q)) :=
    fun p q hpq => Set.disjoint_left.mpr fun x hx hy => hpq (Cap.disjoint hw (m x) hx.2 hy.2)
  have hmeas (p) : MeasurableSet (D p) :=
    ha.inter (measurableSet_le (hm.add_const _).norm measurable_const)
  have hsum : (∑ p, volume.real (D p)) ≤ volume.real A := by
    rw [← measureReal_iUnion_fintype hd hmeas (fun p => measure_ne_top_of_subset (hD p) hv)]
    exact measureReal_mono (Set.iUnion_subset hD) hv
  by_contra h
  have ht (p : Fin n × Fin n) : 400*(volume.real A / w^2) < volume.real (D p) :=
    lt_of_not_ge fun hp => h ⟨_,Cap.unit hw p,hp⟩
  have : Nonempty (Fin n × Fin n) := ⟨⟨⟨0,Nat.succ_pos _⟩,⟨0,Nat.succ_pos _⟩⟩⟩
  have hs := (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => ht p)).trans_le hsum
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by nlinarith : 0 < w^2)] at hs
  have hn : w ≤ (n:ℝ) * 20 := by
    unfold n
    push_cast
    linarith [Nat.lt_floor_add_one (w/20)]
  linarith only [hs,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ w) hn 2) (measureReal_nonneg (μ := volume) (s := A))]

end RoundDrop
