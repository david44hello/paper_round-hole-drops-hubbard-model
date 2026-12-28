-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityBlur

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {m b : Space d → ℂ}

/-- Frequency average with integral one, finite third moment, and
Fourier transform supported on the unit ball. -/
structure Average (b : Space d → ℂ) : Prop where
  meas : Measurable b
  int : Integrable b volume
  total : (∫ t, b t) = 1
  moment : Integrable (fun t => ‖b t‖ * (1+‖t‖)^3) volume
  compact : ∀ y, 1 ≤ ‖y‖ → 𝓕 b y = 0

lemma average_exists (d : Dim) : ∃ b : Space d → ℂ, Average b := by
  let f : ContDiffBump (0 : Space d) := ⟨1/2,1,by norm_num,by norm_num⟩
  let φ : Space d → ℂ := fun x => (f x : ℂ)
  have hc : HasCompactSupport φ := f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp f.contDiff
  let g := hc.toSchwartzMap hs
  let b := 𝓕⁻ g
  have he (y : Space d) : 𝓕 (⇑b) y = φ y := by
    change (𝓕 (𝓕⁻ g)) y = _
    rw [FourierTransform.fourier_fourierInv_eq]
    rfl
  refine ⟨b,b.continuous.measurable,b.integrable,?_,?_,?_⟩
  · have ht := he 0
    have h0 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
    simpa [Real.fourier_eq',φ,h0] using ht
  · have hi := (b.integrable.norm.add ((b.integrable_pow_mul volume 1).const_mul 3)).add
      (((b.integrable_pow_mul volume 2).const_mul 3).add (b.integrable_pow_mul volume 3))
    refine hi.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  intro y hy
  have hz : y ∉ Function.support (⇑f) := by
    rw [f.support_eq,Metric.mem_ball,dist_zero_right]
    exact not_lt.mpr hy
  rw [he]
  exact Complex.ofReal_eq_zero.mpr (not_not.mp hz)

lemma Average.local_blur (h : Average b) (hm : Measurable m) {M : ℝ}
    (hb : ∀ ξ, ‖m ξ‖ ≤ M) {s : ℝ} (hs : 0 < s) : LocalSymbol (blur b m s) := by
  let B (n : ℕ) := Metric.ball (0 : Space d) (n:ℝ)
  let g (n : ℕ) := (B n).indicator m
  have hg (n) : Measurable (g n) := hm.indicator Metric.isOpen_ball.measurableSet
  have hB (n) (ξ) : ‖g n ξ‖ ≤ M := by
    by_cases hh : ξ ∈ B n
    · simpa [g,hh] using hb ξ
    simpa [g,hh] using (norm_nonneg _).trans (hb ξ)
  have hi (n) : Integrable (g n) volume := by
    have : IsFiniteMeasure (volume.restrict (B n)) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      ((integrable_const M).mono' hm.aestronglyMeasurable (Eventually.of_forall hb))
  refine local_limit (R := s⁻¹) (m := fun n => blur b (g n) s) (inv_pos.mpr hs)
    (fun n => blur_meas h.meas (hg n) s)
    (fun n => (blur_prod h.meas h.int (hg n) (hi n) s).integral_prod_left)
    ?_ (fun n => blur_bound h.int (hB n) s) ?_
  · intro n y hy
    rw [blur_inverse h.meas h.int (hg n) (hi n),h.compact,zero_mul]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_comm]
    exact (inv_le_iff_one_le_mul₀ hs).mp hy
  intro ξ
  refine tendsto_integral_of_dominated_convergence (fun t => ‖b t‖*M)
    (fun n => (blur_int h.int (hg n) (hB n) s ξ).aestronglyMeasurable)
    (h.int.norm.mul_const M) (fun n => Eventually.of_forall fun t =>
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB n _) (norm_nonneg _))) ?_
  refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖ξ+s • t‖)]
    with n hn
  have hd : ξ+s • t ∈ B n := by simpa [B,Metric.mem_ball] using hn
  simp only [g,Set.indicator_of_mem hd]

end Rigidity
end RoundDrop
