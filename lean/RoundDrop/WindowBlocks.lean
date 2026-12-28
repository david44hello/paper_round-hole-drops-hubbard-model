-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowTrials

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j k : ℕ} {F : Tuple d j} {e : ℕ → ℝ}

abbrev U (hf : Competitor (whole d) F) := synth (occupied hf)
abbrev T (hf : Competitor (whole d) F) := synth (occupiedDeriv hf)
abbrev A (hf : Competitor (whole d) F) := coeff (occupied hf)

lemma U_ortho (hf : Competitor (whole d) F) : Orthonormal ℂ (occupied hf) :=
  tupleOrtho hf

lemma U_norm (hf : Competitor (whole d) F) (a : Coeff j) : ‖U hf a‖ = ‖a‖ :=
  synth_norm (U_ortho hf) a

lemma U_realizes (hf : Competitor (whole d) F) (a : Coeff j) :
    Realizes F (U hf a) (T hf a) := realizes_synth (occupied_realizes hf) a

lemma add_block (hj : 1 ≤ j) (hf : Minimizes (whole d) F) (he : Levels F e)
    {u : Fin k → Wave d} {v : Fin k → Jets d} (hu : Orthonormal ℂ u)
    (hv : ∀ i, Realizes F (u i) (v i)) (h : ∀ i l, ⟪occupied hf.1 i,u l⟫_ℂ = 0) :
    (∑ i ∈ Finset.range (j+k), e i) ≤ (∑ i ∈ Finset.range j, e i) + ∑ i, ‖v i‖^2 := by
  have ht := trial hf.1 he (show 1 ≤ j+k by omega)
    (v := Fin.append (occupiedDeriv hf.1) v) (append_ortho (U_ortho hf.1) hu h)
    (by
      intro i
      cases i using Fin.addCases with
      | left i => simpa using occupied_realizes hf.1 i
      | right i => simpa using hv i)
  rw [filled hj hf he]
  simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right] using ht

/-- Rotate the occupied frame, keep the complement, and charge the
discarded block at its actual form energy. -/
lemma remove_block (hj : k < j) (hf : Minimizes (whole d) F) (he : Levels F e)
    {v : Fin k → Coeff j} (hv : Orthonormal ℂ v) :
    (∑ i ∈ Finset.range (j-k), e i) + (∑ i, ‖T hf.1 (v i)‖^2) ≤ ∑ i ∈ Finset.range j, e i := by
  obtain ⟨w,hw,ht⟩ := complement_frame (T hf.1) hv hj.le
  have hu : Orthonormal ℂ (fun i => U hf.1 (w i)) := by
    rw [orthonormal_iff_ite]
    intro i l
    rw [synth_inner (U_ortho hf.1),orthonormal_iff_ite.mp hw]
  have h := trial hf.1 he (by omega) hu (fun i => U_realizes hf.1 (w i))
  simp only [T,synth_single] at ht
  rw [filled (by omega) hf he,← ht, add_comm]
  exact add_le_add le_rfl h

/-- Comparison with any one normalized extra direction. The occupied
estimate follows from the two variational sums at j−1 and j+1. -/
lemma compare_one (hj : 2 ≤ j) (hf : Minimizes (whole d) F) (he : Levels F e)
    {x : Wave d} {y : Jets d} (hx : ‖x‖ = 1) (hy : Realizes F x y)
    (ho : ∀ i, ⟪occupied hf.1 i,x⟫_ℂ = 0) (a : Coeff j) :
    ‖T hf.1 a‖ ≤ ‖a‖ * ‖y‖ := by
  by_cases hz : a = 0
  · simp [hz]
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr hz
  let v := (‖a‖ : ℂ)⁻¹ • a
  have hv : ‖v‖ = 1 := by
    simp [v,norm_smul,inv_mul_cancel₀ ha.ne']
  have hl := remove_block (k := 1) (by omega) hf he (v := fun _ => v)
    (orthonormal_subsingleton_iff.mpr fun _ => hv)
  have hu := add_block (k := 1) (by omega) hf he (u := fun _ => x) (v := fun _ => y)
    (orthonormal_subsingleton_iff.mpr fun _ => hx) (fun _ => hy) (fun i _ => ho i)
  simp only [Fin.sum_univ_one] at hl hu
  rw [Finset.sum_range_succ] at hu
  have hs := Finset.sum_range_succ e (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hs
  have ht : ‖T hf.1 v‖ ≤ ‖y‖ := le_of_sq_le_sq
    (by linarith only [hl,hu,hs,he.1 (Nat.sub_le j 1)]) (norm_nonneg _)
  have heq : a = (‖a‖ : ℂ) • v := (smul_inv_smul₀
    (Complex.ofReal_ne_zero.mpr ha.ne') a).symm
  conv_lhs => rw [heq,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact mul_le_mul_of_nonneg_left ht ha.le

/-- k almost empty packets at the upper edge. Subtract Γ, take an
orthonormal basis of the image, and bound the cost in that basis. -/
theorem upper_block (hj : 2 ≤ j) (hf : Minimizes (whole d) F) (he : Levels F e)
    (X : Coeff k →ₗ[ℂ] Wave d) (Y : Coeff k →ₗ[ℂ] Jets d)
    (hx : ∀ c, ‖X c‖ = ‖c‖) (hy : ∀ c, Realizes F (X c) (Y c))
    {r t : ℝ} (ht : t < 1/2)
    (hcost : ∀ c, ‖Y c‖ ≤ r * ‖c‖) (hempty : ∀ c, ‖A hf.1 (X c)‖ ≤ t * ‖c‖) :
    (∑ i ∈ Finset.range (j+k), e i) ≤ (∑ i ∈ Finset.range j, e i) +
      k * (r / (1-2*t))^2 := by
  let B := (A hf.1).comp X
  let R := X - (U hf.1).comp B
  let S := Y - (T hf.1).comp B
  have hB (c) : ‖B c‖ ≤ t * ‖c‖ := hempty c
  have hR (c) : (1-t) * ‖c‖ ≤ ‖R c‖ := by
    have h := norm_sub_norm_le (X c) (U hf.1 (B c))
    rw [hx, U_norm] at h
    change _ ≤ ‖X c - U hf.1 (B c)‖
    linarith only [h,hB c]
  have hs (c) : Realizes F (R c) (S c) := (hy c).sub (U_realizes _ _)
  have ho (c i) : ⟪occupied hf.1 i,R c⟫_ℂ = 0 := remainder_orthogonal (U_ortho hf.1) _ _
  obtain ⟨c,hc⟩ := range_frame R (injective_of_lower R (by linarith : 0 < 1-t) hR)
  refine (add_block (by omega) hf he hc (fun i => hs (c i)) (fun i l => ho (c l) i)).trans
    (add_le_add le_rfl ?_)
  have hbound (z : Coeff k) (hz : ‖R z‖ = 1) : ‖S z‖ ≤ r / (1-2*t) := by
    have h₁ := compare_one hj hf he hz (hs z) (ho z) (B z)
    have h₂ : ‖S z‖ ≤ ‖Y z‖ + ‖T hf.1 (B z)‖ := norm_sub_le _ _
    have h₃ := hR z
    rw [hz] at h₃
    have h₄ := mul_le_mul_of_nonneg_right (hB z) (norm_nonneg (S z))
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; simp [h] at hz)
    apply (le_div_iff₀ (by linarith : 0 < 1-2*t)).mpr
    apply le_of_mul_le_mul_right _ hp
    linarith only [h₁,h₂,h₄,hcost z,mul_le_mul_of_nonneg_right h₃ (norm_nonneg (S z))]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hbound (c i) (hc.1 i)) 2)

end RoundDrop.SpectralWindow
