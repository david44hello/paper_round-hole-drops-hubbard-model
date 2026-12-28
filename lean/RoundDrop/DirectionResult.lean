-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.DirectionSmooth
public import RoundDrop.DirectionChoice

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Metric
namespace Average

variable {d : Dim} {u : Orbitals d}

lemma magnet_int (h : u.IsState) : Integrable u.magnet volume := by
  have : IsFiniteMeasure (volume.restrict u.occupied) :=
    isFiniteMeasure_restrict.mpr h.measure
  have he : u.occupied.indicator u.magnet = u.magnet := by
    funext x
    by_cases hp : x ∈ u.occupied <;> simp [Orbitals.magnet,hp]
  have hi := (integrable_indicator_iff₀ h.occ).mpr ((h.magnet_bound.restrict _).integrable one_le_two)
  rwa [he] at hi

lemma smooth_lip (h : u.IsState) {D : ℝ} (hD : 0 < D)
    (hd : ∀ x, ‖fderiv ℝ (ker d) x‖ ≤ D) :
    ∃ K, LipschitzWith K (smooth u.magnet) := by
  have hi := magnet_int h
  have hv := hi.locallyIntegrable
  let C := D * ∫ t, ‖u.magnet t‖
  have hc : 0 ≤ C := mul_nonneg hD.le (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨⟨C,hc⟩,lipschitzWith_of_nnnorm_fderiv_le (differentiable hv) (fun x => ?_)⟩
  change ‖fderiv ℝ (smooth u.magnet) x‖ ≤ C
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  unfold C
  rw [derivative hv,mul_right_comm,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (Eventually.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (((fderiv ℝ (ker d) (x-t)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))) (norm_nonneg _)

end Average

/-- Mollification by the unit-mass kernel on the half ball. The gradient
controls the change of direction using the very same local defect. -/
theorem direction_smooth (d : Dim) : Splice.Smoothing d := by
  obtain ⟨B,D,hB,hD,hb,hd⟩ := Average.exists_caps d
  have hv : 0 < Average.unitVol d := unit_volume_pos d
  refine ⟨(B^2+D^2)*Average.unitVol d,by positivity,fun u h =>
    ⟨Average.smooth u.magnet,Average.smooth_lip h hD hd,Average.smooth_norm h,?_⟩⟩
  filter_upwards with x
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (Average.deviation h hb x) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (Average.grad_bound h hD hd x) 2)).trans ?_
  rw [mul_pow,mul_pow,← add_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Average.cauchy h x) (by positivity)

end RoundDrop
