-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Regular
public import OptimalBalls.Perimeter
public import OptimalBalls.Extract

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open OptimalBalls (dilate volume_dilate volume_translate)
open Metric
namespace Compact
variable {d : Dim} {j : ℕ} {F : Tuple d j} {L R c C : ℝ} {A : Set (Space d)}

def physical (L : ℝ) (b : Space d) (A : Set (Space d)) :=
  OptimalBalls.translate (dilate L A) b

lemma measurable_physical (hm : MeasurableSet A) (L : ℝ) (b : Space d) :
    MeasurableSet (physical L b A) :=
  (show Measurable (fun x => L⁻¹ • (x-b)) by fun_prop) hm

lemma physical_volume (hL : 0 < L) (b : Space d) (A : Set (Space d)) :
    volume.real (physical L b A) = L^d.toNat * volume.real A := by
  rw [measureReal_def,physical,volume_translate,volume_dilate hL,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hL.le _)]
  rfl

lemma translation_cost_eq (A : Set (Space d)) (L : ℝ) (b : Space d) :
    OptimalBalls.vExc (physical L b A) = OptimalBalls.vExc (dilate L A) := by
  have he (z : Space d) :
      symmDiff (physical L b A) (OptimalBalls.translate (physical L b A) z) =
        OptimalBalls.translate (symmDiff (dilate L A) (OptimalBalls.translate (dilate L A) z)) b := by
    ext x
    simp only [physical,OptimalBalls.translate,Set.mem_symmDiff,Set.mem_ofPred_eq,
      show x - z - b = x - b - z by abel]
  unfold OptimalBalls.vExc
  simp_rw [he,measureReal_def,volume_translate]

lemma shift_scale (hL : 0 < L) (A : Set (Space d)) (z : Space d) :
    volume.real (symmDiff (dilate L A) (OptimalBalls.translate (dilate L A) (L • z))) =
      L^d.toNat * volume.real (symmDiff A (OptimalBalls.translate A z)) := by
  have he : symmDiff (dilate L A) (OptimalBalls.translate (dilate L A) (L • z)) =
      dilate L (symmDiff A (OptimalBalls.translate A z)) := by
    ext x
    simp only [dilate,OptimalBalls.translate,Set.mem_symmDiff,Set.mem_ofPred_eq,smul_sub,
      inv_smul_smul₀ hL.ne']
  rw [he,measureReal_def,volume_dilate hL,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hL.le _)]
  rfl

lemma representative (hj : 1 ≤ j) (hf : Minimizes (whole d) F) (b : Space d)
    (hb : ∀ᵐ x ∂volume, x ∈ phase F → ‖(stretch d j)⁻¹ • (x-b)‖ ≤ R) :
    ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball 0 (R+1) ∧
      A =ᵐ[volume] scaledPhase F b ∧ physical (stretch d j) b A =ᵐ[volume] phase F := by
  let L := stretch d j
  have hL : 0 < L := stretch_pos d hj
  let B := HubbardRegion.support (whole d) F
  obtain ⟨hk,_,he⟩ := ((HubbardRegion.theorem_1_2 d).1 j hj).1 F hf
  let A := (fun x => L • x + b) ⁻¹' B ∩ ball 0 (R+1)
  have hm : MeasurableSet A :=
    ((show Measurable (fun x : Space d => L • x + b) by fun_prop) hk.measurableSet).inter
      measurableSet_ball
  have hP : physical L b A =ᵐ[volume] phase F := by
    filter_upwards [he,hb] with x hx hxb
    change ((L⁻¹ • (x-b) : Space d) ∈ A) = (x ∈ phase F)
    simp only [A,Set.mem_inter_iff,Set.mem_preimage,smul_inv_smul₀ hL.ne',sub_add_cancel,
      B,hx, Metric.mem_ball,dist_zero_right]
    exact propext (and_iff_left_of_imp fun hp => lt_of_le_of_lt (hxb hp) (lt_add_one R))
  refine ⟨A,hm,Set.inter_subset_right,?_,hP⟩
  have hq := (measurePreserving_add_right (volume : Measure (Space d)) b).quasiMeasurePreserving
  have hr := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) hL.ne'
  filter_upwards [hr.ae (hq.ae hP)] with x hx
  change (L⁻¹ • (L • x + b - b) ∈ A) = (L • x + b ∈ phase F) at hx
  rw [add_sub_cancel_right,inv_smul_smul₀ hL.ne'] at hx
  exact hx

lemma density_scaling (hb : Size.Bounds d c C) (hj : 1 ≤ j)
    (hf : Minimizes (whole d) F) {b : Space d}
    (he : physical (stretch d j) b A =ᵐ[volume] phase F) :
    |volume.real A - (rhoStarConst d)⁻¹| ≤
      Size.volumeFactor d C * (surfaceScale d j / j) := by
  have hv := physical_volume (stretch_pos d hj) b A
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  rw [show stretch d j ^ d.toNat = j from scale_pow hj'.le d,measureReal_def,measure_congr he] at hv
  rw [← mul_div_assoc,le_div_iff₀ hj',← abs_of_pos hj',← abs_mul,sub_mul,mul_comm (volume.real A)]
  rw [← hv]
  exact Size.precise_volume hb hj hf

end Compact

end RoundDrop
