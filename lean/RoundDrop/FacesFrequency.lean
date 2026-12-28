-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesWave
public import RoundDrop.FacesFamily
public import RoundDrop.Tilt

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces.Packets
open Set Splice
open scoped Classical

open HubbardSurface.Sec1
variable {d : Dim} {ψ : Space d → ℝ} {z : Spinor} {L : NNReal}

/-- Lebesgue measure on cycle frequencies below the Fermi threshold. -/
def frequencies (d : Dim) : Measure (Space d) := volume.restrict (band d (kappaConst d))

instance finite_frequencies (d : Dim) : IsFiniteMeasure (frequencies d) :=
  isFiniteMeasure_restrict.mpr (band_finite (kappaConst_pos d))

lemma freq_mass (d : Dim) : (frequencies d).real univ = rhoStarConst d := by
  rw [frequencies,measureReal_def,Measure.restrict_apply_univ,← measureReal_def,
    band_volume d (kappaConst_pos d)]
  rfl

lemma freq_int (d : Dim) : Integrable OptimalBalls.kin (frequencies d) := by
  have h : Continuous (OptimalBalls.kin (d := d.toNat)) := by
    unfold OptimalBalls.kin
    fun_prop
  rw [frequencies,band_eq (kappaConst_pos d)]
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    Metric.ball_subset_closedBall

lemma freq_moment (d : Dim) :
    (∫ ξ, OptimalBalls.kin ξ ∂frequencies d) = kappaConst d * rhoStarConst d - aCost d := by
  have he : (∫ ξ, kappaConst d - OptimalBalls.kin ξ ∂frequencies d) = aCost d := by
    rw [frequencies,← integral_indicator (band_measurable d _), ← pressure_value]
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases h : ξ ∈ band d (kappaConst d)
    · rw [indicator_of_mem h,max_eq_left (sub_nonneg.mpr (show OptimalBalls.kin ξ < _ from h).le)]
    rw [indicator_of_notMem h,max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
  rw [integral_sub (integrable_const _) (freq_int d),integral_const,freq_mass,smul_eq_mul] at he
  linarith

lemma mode_square (hl : LipschitzWith L ψ) (hc : HasCompactSupport ψ) (hz : ‖z‖ = 1) :
    SquareField (frequencies d) (mode ψ z) := by
  have h : Continuous (Function.uncurry (mode ψ z)) := by
    have h1 : Continuous ψ := hl.continuous
    unfold Function.uncurry mode plane frequency
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr ?_
  have hi := (hl.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc).integrable_norm_pow
    (p := 2) (by decide)
  simpa only [Function.uncurry,mode,norm_smul,plane_norm,hz,mul_one] using
    hi.mul_prod (integrable_const (μ := frequencies d) (1:ℝ))

lemma deriv_square (hl : LipschitzWith L ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => ‖fderiv ℝ ψ x‖^2) volume := by
  simp_rw [← partial_sq]
  exact integrable_finsetSum _ fun a _ => (memLp_two_iff_integrable_sq
    (partial_mem hl hc (axis (d := d) a)).aestronglyMeasurable).mp (partial_mem hl hc _)

lemma slope_meas (ψ : Space d → ℝ) (hψ : Continuous ψ) (z : Spinor) (a : Fin d.toNat) :
    Measurable (Function.uncurry (slope ψ z a)) := by
  have h : Measurable (fun x => fderiv ℝ ψ x (axis (d := d) a)) :=
    (ContinuousLinearMap.apply ℝ ℝ (axis (d := d) a)).continuous.measurable.comp (measurable_fderiv ℝ ψ)
  have h1 : Measurable ψ := hψ.measurable
  unfold Function.uncurry slope plane frequency
  fun_prop

lemma slope_square (hl : LipschitzWith L ψ) (hc : HasCompactSupport ψ) (hz : ‖z‖ = 1)
    (a : Fin d.toNat) : SquareField (frequencies d) (slope ψ z a) := by
  have hm := (slope_meas ψ hl.continuous z a).aestronglyMeasurable (μ := volume.prod (frequencies d))
  have hp := (memLp_two_iff_integrable_sq hl.continuous.aestronglyMeasurable).mp
    (hl.continuous.memLp_of_hasCompactSupport (μ := volume) hc)
  have hi := ((deriv_square hl hc).mul_prod (integrable_const (μ := frequencies d) (1:ℝ))).add
    (hp.mul_prod (freq_int d))
  refine (memLp_two_iff_integrable_sq_norm hm).mpr (hi.mono' (hm.norm.pow 2) ?_)
  filter_upwards with p
  simp only [Function.uncurry,Pi.add_apply,mul_one,Real.norm_of_nonneg (sq_nonneg _)]
  rw [← slope_total hz]
  exact Finset.single_le_sum (f := fun i => ‖slope ψ z i p.1 p.2‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

lemma sea_family (hl : LipschitzWith L ψ) (hc : HasCompactSupport ψ) (hz : ‖z‖ = 1) :
    Family (frequencies d) (mode ψ z) (slope ψ z) := by
  refine ⟨mode_square hl hc hz, slope_square hl hc hz, fun a => ?_⟩
  have h := slope_square hl hc hz a
  filter_upwards [h.aestronglyMeasurable.prodMk_right,
    (h.integrable_norm_pow (p := 2) (by decide)).prod_left_ae] with ξ hm hi
  have hg : MemLp (fun x => slope ψ z a x ξ) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm).mpr hi
  simp_rw [slope_rule] at hg ⊢
  exact weak_product hl hc (plane_smooth z (frequency ξ)) _ (hg.locallyIntegrable one_le_two)

end Faces.Packets
end RoundDrop
