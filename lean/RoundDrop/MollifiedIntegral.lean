-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupBump

@[expose] public section
noncomputable section
namespace RoundDrop.Mollified

open RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-! Smooth integration over a fixed bounded set. The derivative bound
is local in the free variable and uniform on the compact integration
region. We also use the lemma with parameters that include a radius. -/

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsLocallyFiniteMeasure μ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {s K : Set Y} {F : X → Y → Z}

omit [CompleteSpace Z] in
private lemma derivative (hK : IsCompact K) (hs : MeasurableSet s) (hsub : s ⊆ K)
    (hf : ContDiff ℝ ∞ (Function.uncurry F)) (x : X) :
    HasFDerivAt (fun x => ∫ y in s, F x y ∂μ)
      (∫ y in s, (fderiv ℝ (Function.uncurry F) (x,y)).comp
        (ContinuousLinearMap.inl ℝ X Y) ∂μ) x := by
  let D (z : X × Y) := (fderiv ℝ (Function.uncurry F) z).comp (ContinuousLinearMap.inl ℝ X Y)
  have hd : Continuous D := (hf.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
    hd.continuousOn
  have hm : μ s ≠ ⊤ := measure_ne_top_of_subset hsub hK.measure_lt_top.ne
  have hc (p : X) : Continuous (F p) :=
    hf.continuous.comp (show Continuous (fun y : Y => (p,y)) from continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := fun p y => D (p,y)) (bound := fun _ => C)
    (closedBall_mem_nhds x one_pos)
  · exact Eventually.of_forall fun p => (hc p).aestronglyMeasurable
  · exact (hc x).continuousOn.integrableOn_of_subset_isCompact hK hs hsub hm
  · exact (hd.comp (show Continuous (fun y : Y => (x,y)) from
      continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hs] with y hy p hp
    exact hC (p,y) ⟨hp,hsub hy⟩
  · exact integrableOn_const hm
  · filter_upwards with y p _
    have h := (hf.differentiable (by simp) (p,y)).hasFDerivAt
    have he := h.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p y)
    exact he

private theorem smooth_integral_nat (hK : IsCompact K) (hs : MeasurableSet s)
    (hsub : s ⊆ K) (n : ℕ) (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ n (fun x => ∫ y in s, F x y ∂μ) := by
  induction n generalizing Z with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (derivative (μ := μ) hK hs hsub hf x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (derivative (μ := μ) hK hs hsub hf x).differentiableAt, by simp, ?_⟩
    let G (x : X) (y : Y) := (fderiv ℝ (Function.uncurry F) (x,y)).comp
      (ContinuousLinearMap.inl ℝ X Y)
    have he : fderiv ℝ (fun x => ∫ y in s, F x y ∂μ) =
        fun x => ∫ y in s, G x y ∂μ :=
      funext fun x => (derivative (μ := μ) hK hs hsub hf x).fderiv
    rw [he]
    have hD : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry F)) := hf.fderiv_right (by simp)
    exact ih (F := G) (hD.clm_comp contDiff_const)

theorem smooth_integral (hK : IsCompact K) (hs : MeasurableSet s) (hsub : s ⊆ K)
    (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun x => ∫ y in s, F x y ∂μ) :=
  contDiff_infty.mpr fun n => smooth_integral_nat hK hs hsub n hf

end
end RoundDrop.Mollified
