-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Local
public import RoundDrop.Geometry
public import OptimalBalls.Plancherel
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
open scoped FourierTransform

variable {d : Dim}

def band (d : Dim) (μ : ℝ) := {ξ : Space d | OptimalBalls.kin ξ < μ}

lemma band_eq {μ : ℝ} (hm : 0 < μ) :
    band d μ = Metric.ball (0 : Space d) (Real.sqrt μ / (2 * Real.pi)) := by
  ext ξ
  change (2 * Real.pi * ‖ξ‖)^2 < μ ↔ _
  rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀' (by positivity), Real.lt_sqrt (by positivity)]

lemma band_measurable (d : Dim) (μ : ℝ) : MeasurableSet (band d μ) :=
  (isOpen_lt (by unfold OptimalBalls.kin; fun_prop) continuous_const).measurableSet

lemma band_finite {μ : ℝ} (hm : 0 < μ) : volume (band d μ) ≠ ⊤ := by
  rw [band_eq hm]
  exact measure_ball_ne_top

/-- Unit volume normalization used in the earlier lattice constants. -/
lemma unit_ball_formula (d : Dim) :
    volume.real (Metric.ball (0 : Space d) 1) = unitBallVol d := by
  have hp := Real.pi_pos
  cases d
  · show volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal hp.le]
  · show volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
    ring

theorem band_volume (d : Dim) {μ : ℝ} (hm : 0 < μ) : volume.real (band d μ) = fermiDensity d μ := by
  have hd : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toReal, Dim.toNat]
  rw [band_eq hm, ball_volume_formula _ (by positivity), unit_ball_formula,
    div_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hm.le, hd, fermiDensity,
    show (1:ℝ)/2 * d.toReal = d.toReal/2 by ring]
  ring

def partialWave (μ : ℝ) (f : Space d → Spinor) :=
  𝓕⁻ ((band d μ).indicator (𝓕 f))

/-- Evaluation at x of a low-frequency wave is contraction against
a scalar kernel of squared norm equal to the band volume. -/
theorem band_functional (x : Space d) {μ : ℝ} (hm : 0 < μ) :
    ∃ g : Space d → ℂ, MemLp g 2 volume ∧
      (∫ y, ‖g y‖^2) = fermiDensity d μ ∧ ∀ f : Space d → Spinor, Integrable f volume →
      partialWave μ f x = ∫ y, g y • f y := by
  let B := band d μ
  let z (ξ : Space d) := Complex.exp ((↑(2 * Real.pi * ⟪ξ,x⟫_ℝ) : ℂ) * Complex.I)
  let h := B.indicator z
  have hz : Continuous z := by unfold z; fun_prop
  have hnorm (ξ : Space d) : ‖z ξ‖ = 1 := by simp [z, Complex.norm_exp]
  have hB : MeasurableSet B := band_measurable d μ
  have hv : volume B ≠ ⊤ := band_finite hm
  have hi : Integrable h volume := by
    refine (integrable_indicator_iff hB).mpr ?_
    exact (integrableOn_const (C := (1:ℝ)) hv).mono' hz.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => (hnorm ξ).le)
  have hl : MemLp h 2 volume := by
    haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hv.lt_top⟩
    apply (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr
    exact (memLp_const (1:ℝ)).mono' hz.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => (hnorm ξ).le)
  obtain ⟨hgm, hgn⟩ := OptimalBalls.plancherel hi hl
  refine ⟨𝓕 h, hgm, hgn.trans ?_, ?_⟩
  · have he : (fun ξ => ‖h ξ‖^2) = B.indicator (fun _ => (1:ℝ)) := by
      ext ξ
      by_cases hb : ξ ∈ B <;> simp [h,hb,hnorm]
    rw [he, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    exact band_volume d hm
  intro f hf
  have eq := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
    Real.continuous_fourierChar continuous_inner hi hf
  rw [flip_innerₗ] at eq
  change (∫ ξ, 𝓕 h ξ • f ξ) = ∫ ξ, h ξ • 𝓕 f ξ at eq
  rw [eq, partialWave, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  by_cases hb : ξ ∈ band d μ <;> simp [h, B, hb, z]

end RoundDrop
