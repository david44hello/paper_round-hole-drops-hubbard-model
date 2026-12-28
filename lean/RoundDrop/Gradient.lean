-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.DensityBound
public import HubbardRegion.Size.Localizer
public import HubbardRegion.Growth.Bump

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Growth HubbardRegion.Variation HubbardRegion.Size
variable {d : Dim} {j : ℕ} {F : Tuple d j} {c C : ℝ}

def rawGradient (F : Tuple d j) (x : Space d) := ∑ i, ∑ a, ‖F.grad i a x‖^2

lemma raw_coercive (F : Tuple d j) (x : Space d) :
    alpha d / 2 * rawGradient F x ≤ kineticDensity F x := by
  unfold rawGradient kineticDensity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    simpa using Closure.two_squares _ (alpha_pos d) (alpha_le_one d)
      0 (F.grad i a x) (project F x (F.grad i a x)) 0

lemma gradient_integral (hf : SobolevTuple (whole d) F) (p : Space d) :
    alpha d / 2 * (∫ x in Metric.ball p 1, rawGradient F x) ≤ kinetic (whole d) F := by
  have hi : Integrable (rawGradient F) volume := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun a _ => ((hf i).2 a).1.integrable_norm_pow (p := 2) (by decide)
  have ht : Integrable (kineticDensity F) volume := Ortho.integrable_cost hf
  rw [Direct.kinetic_eq Closure.chart_whole hf, ← integral_const_mul]
  exact le_trans (integral_mono (hi.integrableOn.const_mul _) ht.integrableOn (raw_coercive F))
    (setIntegral_le_integral ht (Eventually.of_forall (kineticDensity_nonneg F)))

lemma localizer_gradient (p : Space d) {χ : Space d → ℝ} {dχ : Fin d.toNat → Space d → ℝ}
    {K : ℝ} (h : Localizer (whole d) p 2 1 K χ dχ) (x : Space d) (hx : x ∈ Metric.ball p 1) :
    rawGradient (weighted F χ dχ) x = rawGradient F x := by
  have he : χ =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    exact h.inner z (by simpa only [localBall,whole,Set.image_id] using hz)
  have hd (i) : dχ i x = 0 := by
    have hder : dχ i x = fderiv ℝ χ x (axis i) := h.smooth.derivative i x
    rw [hder,he.fderiv_eq]
    simp
  simp [rawGradient,weighted,he.eq_of_nhds,hd]

lemma inner_cut (d : Dim) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Space d, ∃ χ dχ, Localizer (whole d) p 2 1 K χ dχ := by
  obtain ⟨K,hK,h⟩ := ball_bump d
  have hA : Atlas (whole d) 2 :=
    ⟨continuous_id, Function.surjective_id, (whole_atlas d).shift,
      fun _ => ⟨_,Density.euclidean _, Set.subset_univ _⟩⟩
  refine ⟨K/2,half_pos hK,fun p => ?_⟩
  obtain ⟨φ,hs,hc,ht,hr,hi,hg⟩ := h p 2 (by norm_num)
  exact localizer_of_bump hA le_rfl (by norm_num) (φ := φ) ⟨hs,hc,ht⟩ hr
    (by simpa using hi) hg

theorem local_gradient_bound (hb : Bounds d c C) :
    ∃ L : ℝ, 0 < L ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
      ∀ y : Space d, (∫ x in Metric.ball y 1, rawGradient F x) ≤ L := by
  obtain ⟨M,hM,hm⟩ := density_cap hb
  obtain ⟨K,hK,hcut⟩ := inner_cut d
  let B := 2 ^ d.toNat * volume.real (Metric.ball (0:Space d) 1) * M
  let D := cost (whole d) 1 + (d.toNat : ℝ)*K^2
  have hB : 0 < B := by unfold B; have := unit_volume_pos d; positivity
  have hD : 0 ≤ D := add_nonneg (one_nonneg d) (by positivity)
  have hα := half_pos (alpha_pos d)
  refine ⟨D*B / (alpha d / 2) + 1, by positivity, fun j hj F hf p => ?_⟩
  haveI : NeZero j := ⟨by omega⟩
  obtain ⟨χ,dχ,h⟩ := hcut p
  let G := weighted F χ dχ
  have ha := whole_atlas d
  have hg := h.smooth.mul ha hf.1.1.1
  have hlow := gradient_integral hg p
  have he : (∫ x in Metric.ball p 1, rawGradient G x) =
      (∫ x in Metric.ball p 1, rawGradient F x) :=
    setIntegral_congr_fun measurableSet_ball (fun x hx => localizer_gradient p h x hx)
  rw [he] at hlow
  have hkin := (stable hf (whole_increment d j)).cut h.smooth ha
  have hcost := h.error ha hf.1.1.1
  have hint : Integrable (density F) volume := density_integrable hf.1.1.1
  have hmass : (∫ x in localBall (whole d) p 2, density F x) ≤ B := by
    simp only [localBall,whole,Set.image_id]
    refine (integral_mono_ae hint.integrableOn (integrableOn_const measure_ball_ne_top)
      (ae_restrict_of_ae (hm j hj F hf))).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,ball_volume_formula p (by norm_num)]
  have hcutmass : (∫ x, density G x) ≤ B := by
    refine le_trans ?_ hmass
    rw [← integral_indicator (ball_meas ha p 2)]
    refine integral_mono (density_integrable hg) (hint.indicator (ball_meas ha p 2)) fun x => ?_
    by_cases hx : x ∈ localBall (whole d) p 2
    · rw [Set.indicator_of_mem hx, scaled_density (F := F) (c := χ x) (fun _ => rfl)]
      exact mul_le_of_le_one_left (density_nonneg F x) (pow_le_one₀ (h.range x).1 (h.range x).2)
    simp [G,weighted,density,(h.outer x hx).1,Set.indicator_of_notMem hx]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  rw [le_div_iff₀' hα]
  refine hlow.trans (hkin.trans ?_)
  unfold D
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hcutmass (one_nonneg d))
    (hcost.trans (mul_le_mul_of_nonneg_left hmass (by positivity)))

end RoundDrop
