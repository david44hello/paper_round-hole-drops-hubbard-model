-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WeakTest

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
variable {d : Dim} {f g : Space d → Spinor}

lemma compact_weak_symbol {R : ℝ} (hc : ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0)
    {a : Fin d.toNat} (hw : WeakPartial (axis a) f g)
    (b : ContDiffBump (0 : Space d)) (hb : R ≤ b.rIn) (ξ : Space d) :
    𝓕 (fun x => b x • g x) ξ =
      -((↑(-2 * Real.pi * ξ a : ℝ) * Complex.I : ℂ) • 𝓕 f ξ) := by
  let ψ := fun x => (b x : ℂ) * character ξ x
  have hs : ContDiff ℝ ∞ ψ := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul (character_smooth ξ)
  have hψ : HasCompactSupport ψ :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have ht := complex_test hw hs hψ
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_smul]
  refine Eq.trans (b := ∫ x, ψ x • g x) ?_ (ht.trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards with x
    change character ξ x • (b x • g x) = ((b x : ℂ) * character ξ x) • g x
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
      smul_smul, mul_comm]
  · apply integral_congr_ae
    filter_upwards [hc] with x hx
    by_cases he : R ≤ ‖x‖
    · simp [hx he]
    have hmem : x ∈ Metric.ball (0 : Space d) b.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (lt_of_not_ge he).trans_le hb
    have hagree : ψ =ᶠ[𝓝 x] character ξ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
      simp [ψ, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
    rw [hagree.fderiv_eq, character_derivative, mul_comm, mul_smul]
    rfl

lemma derivative_frequency {R : ℝ} (hc : ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0)
    {a : Fin d.toNat} (hw : WeakPartial (axis a) f g) (hg : MemLp g 2 volume) :
    Integrable (fun ξ => (2 * Real.pi * ξ a)^2 * ‖𝓕 f ξ‖^2) volume := by
  let b : ContDiffBump (0 : Space d) :=
    ⟨max 1 R, max 1 R + 1, lt_max_of_lt_left one_pos, lt_add_one _⟩
  have hi := hw.2.1.integrable_smul_left_of_hasCompactSupport b.continuous b.hasCompactSupport
  have h2 : MemLp (fun x => b x • g x) 2 volume := by
    refine hg.of_le (b.continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
    filter_upwards with x
    change ‖b x • g x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
  have hF := MemLp.ae_eq (Plancherel.forward_ae hi h2) (Lp.memLp _)
  refine (hF.integrable_norm_pow (p := 2) (by decide)).congr ?_
  filter_upwards with ξ
  rw [compact_weak_symbol hc hw b (le_max_right _ _) ξ]
  simp [norm_smul, norm_mul, Real.norm_eq_abs, mul_pow]

theorem finite_momentum (d : Dim) : FiniteMomentum d := by
  rintro f g hf _ ⟨R,hR⟩
  have hi (a : Fin d.toNat) := derivative_frequency (f := f) (g := g a) hR
    (a := a) (hf.2 a).2 (hf.2 a).1
  refine (integrable_finsetSum Finset.univ fun a _ => hi a).congr ?_
  filter_upwards with ξ
  simp only [OptimalBalls.kin, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, Finset.mul_sum]

end RoundDrop
