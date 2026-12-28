-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.AlignedMaskLine
public import RoundDrop.SpliceProfiles

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Splice Splice.AlignedMask SpinFrame
namespace Turning
variable {d : Dim} {w : ℝ} {p m : Direction} {Q : Window d} {x : Space d}

/-- Normalization capped at the scale ε. -/
def clip (ε : ℝ) (v : Spinor) : Spinor := (max ‖v‖ ε)⁻¹ • v

variable {ε : ℝ}

lemma clip_le (h : 0 < ε) (v : Spinor) : ‖clip ε v‖ ≤ 1 := by
  have ha : 0 < max ‖v‖ ε := lt_max_of_lt_right h
  rw [clip,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha,mul_one]
  exact le_max_left _ _

lemma clip_unit (h : 0 < ε) {v : Spinor} (hv : ε ≤ ‖v‖) : ‖clip ε v‖ = 1 := by
  have ha := h.trans_le hv
  rw [clip,max_eq_left hv,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,
    inv_mul_cancel₀ ha.ne']

lemma clip_sub (h : 0 < ε) (v z : Spinor) :
    ‖clip ε v - clip ε z‖ ≤ 2/ε * ‖v-z‖ := by
  let s (v : Spinor) := max ‖v‖ ε
  have hs (u) : 0 < s u := lt_max_of_lt_right h
  have hm (u) : s u • clip ε u = u := smul_inv_smul₀ (hs u).ne' _
  have he : s v • (clip ε v - clip ε z) = v - z + (s z - s v) • clip ε z := by
    rw [smul_sub,sub_smul,hm,hm]
    abel
  have hmz : |s z - s v| ≤ ‖v-z‖ := by
    rw [abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  rw [div_mul_eq_mul_div,le_div_iff₀ h,mul_comm _ ε]
  calc
    _ ≤ s v * ‖clip ε v - clip ε z‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    _ = ‖v - z + (s z - s v) • clip ε z‖ := by
      rw [← he,norm_smul,Real.norm_of_nonneg (hs v).le]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,two_mul]
      exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) (clip_le h z)).trans hmz)

/-- Projecting before normalizing chooses the phase relative to the exterior spinor. -/
def target (w : ℝ) (p m : Direction) := clip (1/w) (proj m (baseSpinor p))

lemma target_diff (hw : 0 < w) (hp : ‖p‖ = 1) (m n : Direction) :
    ‖target w p m - target w p n‖ ≤ 4*w * ‖m-n‖ := by
  have hl := proj_sub m n (baseSpinor p)
  rw [baseSpinor_norm hp,mul_one] at hl
  refine (clip_sub (by positivity : 0 < 1/w) _ _).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq ?_)
  rw [one_div,div_inv_eq_mul]
  ring

lemma fixed_clip {a : Direction} {z : Spinor} (hz : line a z = z) (ε : ℝ) :
    line a (clip ε z) = clip ε z := by
  change pauliProject a z = z at hz
  change pauliProject a (_ • z) = _
  rw [pauliProject_real_smul, hz]
  rfl

lemma target_fixed (w : ℝ) (p : Direction) (hm : 1/2 < ‖m‖) :
    line (direction m) (target w p m) = target w p m :=
  fixed_clip (proj_aligned hm _) _

end Turning

end RoundDrop
