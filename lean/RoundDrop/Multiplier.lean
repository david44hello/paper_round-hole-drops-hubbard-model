-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Gradient
public import HubbardRegion.Pieces.SobolevProduct
import all HubbardRegion.Pieces.SobolevProduct

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Pieces HubbardRegion.Variation HubbardRegion.Closure
variable {d : Dim} {j : ℕ} {F : Tuple d j} {f : Space d → ℝ} {K : NNReal}

lemma dAxis_bounded (h : LipschitzWith K f) (a : Fin d.toNat) :
    MemLp (dAxis a f) ∞ volume := by
  apply memLp_top_of_bound _ (K : ℝ)
  · refine Eventually.of_forall fun x => ?_
    unfold dAxis
    refine ((fderiv ℝ f x).le_opNorm (axis a)).trans ?_
    simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h
  · have he : Continuous (fun A : Space d →L[ℝ] ℝ => A (axis a)) :=
      continuous_id.clm_apply continuous_const
    exact (he.measurable.comp (measurable_fderiv ℝ f)).aestronglyMeasurable

/-- Apply the weak product formula locally. Neither compact support nor an
a priori global bound on the Lipschitz factor is needed for this part. -/
lemma distributional_mul (h : LipschitzWith K f) {v : Space d → Spinor}
    {dv : Fin d.toNat → Space d → Spinor} (hv : H1 (whole d) v dv) (a : Fin d.toNat)
    (ψ : Space d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, ψ x • (f x • dv a x + dAxis a f x • v x)) =
      -(∫ x, fderiv ℝ ψ x (axis (d := d) a) • (f x • v x)) := by
  have h₁ : CoverVecH1 (d := d) f (fun b => dAxis b f) := by
    refine ⟨fun R => (OAI.Bernoulli.LipschitzSobolev.h1_ball h 0 R).1,fun b => ⟨?_,?_⟩⟩
    · intro R
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space d) R)) :=
        isFiniteMeasure_restrict.mpr measure_ball_ne_top
      exact ((dAxis_bounded h b).restrict _).mono_exponent le_top
    · intro φ hp ht
      have htest := OAI.Bernoulli.LipschitzSobolev.weakGradient h Set.univ φ
        ⟨hp,ht,Set.subset_univ _⟩ (axis (d := d) b)
      simpa only [setIntegral_univ,inner_gradient_left,smul_eq_mul,dAxis,mul_comm, neg_neg]
        using congrArg Neg.neg htest.symm
  have h₂ : CoverVecH1 (d := d) v dv :=
    ⟨fun _ => (show MemLp v 2 volume from hv.1).restrict _, fun b =>
      ⟨fun _ => (show MemLp (dv b) 2 volume from (hv.2 b).1).restrict _,(hv.2 b).2.2.2⟩⟩
  exact coverVecH1_weak_smul h₁ h₂ a ψ hψ hc

lemma vanish_tuple (h : SobolevTuple (whole d) F) : Vanish volume F :=
  vanish_of_components (D := whole d)
    (fun i a => chart_zero chart_whole (h i).1 ((h i).2 a).1
      (interior_zero chart_whole.1 (lift_interior chart_whole h) i a))

lemma supported_weight (h : Continuous f) (hj : 1 ≤ j) (hf : Minimizes (whole d) F) :
    MemLp ((phase F).indicator f) ∞ volume := by
  obtain ⟨R,hR⟩ := bounded_region hj hf
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn
    h.continuousOn
  refine memLp_top_of_bound (h.aestronglyMeasurable.indicator₀ (tuple_phase hf.1)) (max B 0) ?_
  filter_upwards [hR] with x hx
  by_cases hp : x ∈ phase F
  · rw [Set.indicator_of_mem hp]
    exact (hB x (by simpa [Metric.mem_closedBall] using (hx hp).le)).trans (le_max_left _ _)
  rw [Set.indicator_of_notMem hp,norm_zero]
  exact le_max_right _ _

lemma lip_weight (hj : 1 ≤ j) (hf : Minimizes (whole d) F) (h : LipschitzWith K f) :
    SobolevTuple (whole d) (weighted F f (fun a => dAxis a f)) := by
  have hb := supported_weight h.continuous hj hf
  have hs := hf.1.1.1
  intro i
  have hv : MemLp (fun x => f x • F.value i x) 2 volume := by
    refine (hb.smul (tupleL2 hf.1 i)).ae_eq ?_
    filter_upwards with x
    by_cases hp : x ∈ phase F <;> simp [hp, show x ∉ phase F → F.value i x = 0 from
      fun hx => zero_off_phase F hx i]
  refine ⟨hv,fun a => ?_⟩
  have hg : MemLp (fun x => f x • F.grad i a x) 2 volume := by
    refine (hb.smul (show MemLp (F.grad i a) 2 volume from ((hs i).2 a).1)).ae_eq ?_
    filter_upwards [vanish_tuple hs] with x hx
    by_cases hp : x ∈ phase F
    · simp [hp]
    simp [hp,hx hp i a]
  have hw := hg.add ((dAxis_bounded h a).smul (tupleL2 hf.1 i))
  exact ⟨hw,hv.locallyIntegrable (by norm_num),hw.locallyIntegrable (by norm_num),
    distributional_mul h (hs i) a⟩

end RoundDrop
