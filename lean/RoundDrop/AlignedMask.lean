-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.AlignedMaskSpeed

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

namespace AlignedMask

/-- A common coefficient for the lost mass and the speed. It does not
depend on the Lipschitz constant of the smoothed direction field. -/
def coefficient (d : Dim) (K : NNReal) (w C : ℝ) :=
  (4*w^2 + (1+w^2)*speedFactor d K)*C

lemma coefficient_pos (d : Dim) (K : NNReal) {w C : ℝ} (hw : 1 ≤ w) (hc : 0 < C) :
    0 < coefficient d K w C := by
  have hp := speedFactor_nonneg d K
  have hw' : 0 < w := zero_lt_one.trans_le hw
  unfold coefficient
  positivity

lemma charge (d : Dim) (K : NNReal) {w C a b z : ℝ} (hw : 1 ≤ w)
    (h : a^2 + b^2 ≤ C*z) :
    4*a ≤ 1/w^2 + coefficient d K w C*z ∧
    (1+w^2) * (speedFactor d K * (a^2+b^2)) ≤ coefficient d K w C*z := by
  have hp := speedFactor_nonneg d K
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have ha : a^2 ≤ C*z := (le_add_of_nonneg_right (sq_nonneg b)).trans h
  have hcz := (sq_nonneg _).trans ha
  have hy : 4*a ≤ 1/w^2 + 4*w^2*a^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < w^2)]
    linarith only [sq_nonneg (1 - 2*w^2*a)]
  unfold coefficient
  rw [mul_assoc _ C z,add_mul]
  constructor
  · exact hy.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))))
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

theorem data {θ : Cutoff} {K : NNReal} (hK : LipschitzWith K θ.θ)
    (Q : Window d) {w : ℝ} (hw : 1 ≤ w) {u : Orbitals d} {m : Space d → Direction}
    {C : ℝ} (hu : u.IsState) (hm : Smoothed u m C) :
    MaskData Q u m w (coefficient d K w C) (make θ Q w m) := by
  obtain ⟨⟨L,hL⟩,_,he⟩ := hm
  have hl := make_lip hK Q hw hL
  refine ⟨⟨_,hl⟩,fun x => blend_le (gate_range θ Q w x) (m x),
    fun _ => make_keep θ Q hw m,fun _ _ => make_align θ Q hw m,?_,?_⟩
  · filter_upwards [hu.unit,he] with x hx hs _ v hv
    exact (blend_loss (gate_range θ Q w x) hx (m x) v hv).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (charge d K hw hs).1 (sq_nonneg _)))
  filter_upwards [hu.unit,he,hL.ae_differentiableAt,hl.ae_differentiableAt] with x hx hs hd hD _
  exact (mul_le_mul_of_nonneg_left (total_speed hK Q hw hd hD hx) (by positivity)).trans
    (charge d K hw hs).2

end AlignedMask

/-- The Pauli mask for the joining construction. On the turning collar
it projects onto the smoothed direction wherever its norm exceeds one
half, and it is the identity at depths greater than three widths. -/
theorem mask (d : Dim) : Mask d := by
  intro θ C hc w hw
  obtain ⟨K,hK⟩ := Blowup.cutoff_lip θ
  exact ⟨_,AlignedMask.coefficient_pos d K hw hc,fun Q _ _ hu hm =>
    ⟨_,AlignedMask.data hK Q hw hu hm⟩⟩

end RoundDrop.Splice
