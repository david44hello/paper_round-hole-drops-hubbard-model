-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupScale

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

def rampAngle (t : ℝ) := Real.pi / 2 * Real.smoothTransition (t-1)

lemma rampAngle_range (t : ℝ) : rampAngle t ∈ Set.Icc (0:ℝ) (Real.pi/2) :=
  ⟨mul_nonneg (half_pos Real.pi_pos).le (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (half_pos Real.pi_pos).le (Real.smoothTransition.le_one _)⟩

lemma rampAngle_smooth : ContDiff ℝ ∞ rampAngle := by
  unfold rampAngle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun t : ℝ => t-1) by fun_prop))

/-- A concrete admissible transition, with the complementary cosine
ensuring smoothness of the other square root. -/
def transition : RoundDrop.Cutoff where
  θ t := Real.sin (rampAngle t)
  smooth := rampAngle_smooth.sin
  partner := by
    have he : (fun t => Real.sqrt (1 - Real.sin (rampAngle t) ^ 2)) =
        fun t => Real.cos (rampAngle t) := by
      funext t
      have ht := rampAngle_range t
      have hp := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        ((neg_nonpos.mpr (half_pos Real.pi_pos).le).trans ht.1) ht.2
      rw [show 1 - Real.sin (rampAngle t) ^ 2 = Real.cos (rampAngle t) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (rampAngle t)], Real.sqrt_sq hp]
    rw [he]
    exact rampAngle_smooth.cos
  range t := ⟨Real.sin_nonneg_of_nonneg_of_le_pi (rampAngle_range t).1
    ((rampAngle_range t).2.trans (half_lt_self Real.pi_pos).le), Real.sin_le_one _⟩
  before t ht := by simp [rampAngle, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)]
  after t ht := by
    simp [rampAngle, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1)]

def shiftLaw (f : ContDiffBump (0 : Space d)) : Measure (Space d) :=
  volume.withDensity (fun y => ENNReal.ofReal (f.normed volume y))

instance (f : ContDiffBump (0 : Space d)) : IsProbabilityMeasure (shiftLaw f) := by
  constructor
  rw [shiftLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal f.integrable_normed
      (ae_of_all _ fun y => f.nonneg_normed y), f.integral_normed, ENNReal.ofReal_one]

lemma small_shiftLaw (Q : Window d) {δ : ℝ} (f : ContDiffBump (0 : Space d))
    (h : f.rOut ≤ δ^2*Q.s) : ∀ᵐ y ∂shiftLaw f, SmallShift Q δ y := by
  apply (ae_withDensity_iff (f.continuous_normed.measurable.ennreal_ofReal)).mpr
  filter_upwards with y hy i
  have hm : y ∈ Function.support (f.normed volume) := by
    exact fun hh => hy (by rw [hh, ENNReal.ofReal_zero])
  rw [f.support_normed_eq, mem_ball, dist_zero_right] at hm
  have hi := PiLp.norm_apply_le (Q.U.symm y) i
  rw [Real.norm_eq_abs,LinearIsometryEquiv.norm_map] at hi
  exact hi.trans (hm.le.trans h)

def kernelBump (Q : Window d) (δ : ℝ) (hs : 0 < Q.s) (hδ : 0 < δ) :
    ContDiffBump (0 : Space d) :=
  ⟨δ^2*Q.s/2, δ^2*Q.s, half_pos (by positivity), half_lt_self (by positivity)⟩

/-- Open regularity question for one explicit integrand and the radial
bump above. A proof can change variables inside the translated cube to
obtain a smooth integral over a fixed domain. -/
def Extension (d : Dim) : Prop :=
  ∀ (Q : Window d) (δ : ℝ) (hs : 0 < Q.s) (hδ : 0 < δ), δ ≤ 1/8 →
    ∃ H : ℝ × Space d → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x,
        macroscopic transition Q δ (shiftLaw (kernelBump Q δ hs hδ)) u x = H (u,x)

theorem mollification_of_extension (h : Extension d) : Mollification d := by
  refine ⟨transition,?_⟩
  intro Q hs δ hδ hd
  let f := kernelBump Q δ hs hδ
  obtain ⟨H,hh⟩ := h Q δ hs hδ hd
  exact ⟨shiftLaw f, H, inferInstance, small_shiftLaw Q f le_rfl, hh⟩

end RoundDrop.Blowup
