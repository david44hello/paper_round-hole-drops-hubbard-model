-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupPrice

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {Φ : α → Space d → ℝ} {K : NNReal}

omit [SecondCountableTopology α] in
private lemma value_int (hc : Continuous (Function.uncurry Φ)) (hb : ∀ t x, ‖Φ t x‖ ≤ 1)
    (x : Space d) : Integrable (fun t => Φ t x) μ := by
  have hm : Continuous (fun t => Φ t x) :=
    hc.comp (continuous_id.prodMk continuous_const)
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun t => hb t x)

/-- Differentiate the integral of a uniformly Lipschitz family. Rademacher
first applies to each test separately, then Fubini exchanges null sets. -/
theorem derivative_average (hc : Continuous (Function.uncurry Φ)) (hb : ∀ t x, ‖Φ t x‖ ≤ 1)
    (hl : ∀ t, LipschitzWith K (Φ t)) :
    ∀ᵐ x ∂volume, ∀ a, dAxis a (fun y => ∫ t, Φ t y ∂μ) x = ∫ t, dAxis a (Φ t) x ∂μ := by
  have hd : ∀ᵐ x ∂volume, ∀ᵐ t ∂μ, DifferentiableAt ℝ (Φ t) x :=
    (Measure.ae_ae_comm (p := fun t x => DifferentiableAt ℝ (Φ t) x)
      (measurableSet_of_differentiableAt_with_param ℝ hc)).mp
        (ae_of_all _ fun t => (hl t).ae_differentiableAt)
  filter_upwards [hd] with x hx
  have hm : Measurable (fun t => fderiv ℝ (Φ t) x) :=
    (measurable_fderiv_with_param ℝ hc).comp (measurable_id.prodMk measurable_const)
  obtain ⟨hi,he⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun y t => Φ t y) (x₀ := x) (bound := fun _ => (K:ℝ))
    Filter.univ_mem (fun y _ => (value_int (μ := μ) hc hb y).aestronglyMeasurable)
    (value_int hc hb x) hm.aestronglyMeasurable (ae_of_all _ fun t y _ =>
      by simpa [dist_eq_norm] using (hl t).dist_le_mul y x)
    (integrable_const _) (hx.mono fun t ht => ht.hasFDerivAt)
  intro a
  rw [dAxis, he.fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

variable {j : ℕ} {F : Tuple d j}

lemma local_int (hf : Competitor (whole d) F) :
    Integrable (pureState F).localExcess volume := by
  have ht : Integrable (pureState F).kineticAt volume :=
    (show Integrable (kineticDensity F) volume from Ortho.integrable_cost hf.1.1).congr
      (pure_kinetic hf).symm
  have ha : Integrable ((phase F).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ (tuple_phase hf)).mpr (integrableOn_const hf.2.1)
  unfold Orbitals.localExcess
  rw [pure_rho, pure_region]
  exact (ht.sub' ((tuple_integrable hf).const_mul _)).add (ha.const_mul _)

lemma slope_int (hf : Competitor (whole d) F) (a : Fin d.toNat) :
    Integrable ((pureState F).halfSlope a) volume := by
  have hi := integrable_finsetSum Finset.univ fun i _ =>
    Closure.intReal (tupleL2 hf i) (show MemLp (F.grad i a) 2 volume from ((hf.1.1 i).2 a).1)
  change Integrable (fun x => (pureState F).halfSlope a x) volume
  simpa only [Orbitals.halfSlope, pure_sum, pure_grad, pure_value, Closure.inner_re,
    RCLike.re_to_complex] using hi

/-- The local action commutes with any continuous, uniformly bounded
and uniformly Lipschitz family of multipliers. -/
theorem action_average (hf : Competitor (whole d) F)
    (hc : Continuous (Function.uncurry Φ)) (hb : ∀ t x, ‖Φ t x‖ ≤ 1)
    (hl : ∀ t, LipschitzWith K (Φ t)) :
    Integrable (fun t => (pureState F).localEnergy (Φ t)) μ ∧
    (∫ t, (pureState F).localEnergy (Φ t) ∂μ) =
      (pureState F).localEnergy (fun y => ∫ t, Φ t y ∂μ) := by
  let u := pureState F
  let B (t : α) (x : Space d) := Φ t x * u.localExcess x +
    ∑ a, dAxis a (Φ t) x * u.halfSlope a x
  have hm (a : Fin d.toNat) : Measurable (fun z : α × Space d => dAxis a (Φ z.1) z.2) :=
    measurable_fderiv_apply_const_with_param ℝ hc (axis a)
  have hd (a : Fin d.toNat) (t : α) (x : Space d) : ‖dAxis a (Φ t) x‖ ≤ (K:ℝ) := by
    apply ((fderiv ℝ (Φ t) x).le_opNorm (axis a)).trans
    simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (hl t)
  have hB : Integrable (Function.uncurry B) (μ.prod volume) := by
    have h₁ := ((local_int hf).comp_snd μ).bdd_mul hc.aestronglyMeasurable
      (ae_of_all _ fun z => hb z.1 z.2)
    have h₂ (a : Fin d.toNat) := ((slope_int hf a).comp_snd μ).bdd_mul
      (hm a).aestronglyMeasurable (ae_of_all _ fun z => hd a z.1 z.2)
    exact h₁.add (integrable_finsetSum _ fun a _ => h₂ a)
  refine ⟨hB.integral_prod_left, ?_⟩
  change (∫ t, ∫ x, B t x ∂volume ∂μ) = _
  rw [integral_integral_swap hB]
  apply integral_congr_ae
  filter_upwards [derivative_average (μ := μ) hc hb hl] with x hx
  have hv (a : Fin d.toNat) : Integrable (fun t => dAxis a (Φ t) x * u.halfSlope a x) μ := by
    have hmeas : Measurable (fun t => dAxis a (Φ t) x) :=
      (hm a).comp (measurable_id.prodMk measurable_const)
    exact ((integrable_const (K:ℝ)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun t => hd a t x)).mul_const _
  unfold B
  rw [integral_add ((value_int hc hb x).mul_const _) (integrable_finsetSum _ fun a _ => hv a),
    integral_mul_const, integral_finsetSum _ fun a _ => hv a]
  simp only [integral_mul_const, hx]
  rfl

end RoundDrop.Blowup
