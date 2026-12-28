-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Lower
public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Compact
open TopologicalSpace
open scoped NNReal

lemma bounded_measures {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (μ : ℕ → FiniteMeasure X) {M : ℝ} (hm : ∀ i, ((μ i).mass : ℝ) ≤ M) :
    ∃ (k : ℕ → ℕ) (ν : FiniteMeasure X), StrictMono k ∧ Tendsto (μ ∘ k) atTop (𝓝 ν) := by
  have hmem (i : ℕ) : (μ i).mass ∈ Set.Icc (0:ℝ≥0) M.toNNReal :=
    ⟨zero_le,NNReal.le_toNNReal_of_coe_le (hm i)⟩
  obtain ⟨a,_,k,hk,ha⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := M.toNNReal)).isSeqCompact hmem
  obtain ⟨p,l,hl,hp⟩ := CompactSpace.tendsto_subseq (fun n => (μ (k n)).normalize)
  refine ⟨k ∘ l, a • p.toFiniteMeasure, hk.comp hl, ?_⟩
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have h := (ha.comp hl.tendsto_atTop).smul
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp f)
  rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]
  refine h.congr fun i => ?_
  change (μ (k (l i))).mass • (∫ x, f x ∂((μ (k (l i))).normalize : Measure X)) =
    ∫ x, f x ∂(μ (k (l i)) : Measure X)
  rw [← integral_smul_nnreal_measure]
  exact congrArg (fun m : FiniteMeasure X => ∫ x, f x ∂(m : Measure X))
    (μ (k (l i))).self_eq_mass_smul_normalize.symm

variable {d : Dim}

/-- Compact support makes zero extension to the point at infinity continuous. -/
lemma zero_extension {f : Space d → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ F : BoundedContinuousFunction (OnePoint (Space d)) ℝ, (∀ x : Space d, F x = f x) ∧
      ∀ x ∉ Set.range (OnePoint.some : Space d → OnePoint (Space d)), F x = 0 := by
  have h : Tendsto f (coclosedCompact (Space d)) (𝓝 0) := by
    exact tendsto_const_nhds.congr' (hasCompactSupport_iff_eventuallyEq.mp hs).symm
  let F := OnePoint.continuousMapMk (⟨f,hc⟩ : C(Space d,ℝ)) 0 h
  refine ⟨BoundedContinuousFunction.mkOfCompact F,fun x => rfl,fun x hx => ?_⟩
  rw [OnePoint.notMem_range_coe_iff.mp hx]
  rfl

/-- No tightness is required. Mass at infinity can be discarded for
continuous compactly supported test functions. -/
theorem vague_subseq (μ : ℕ → Measure (Space d)) (hf : ∀ i, IsFiniteMeasure (μ i))
    {M : ℝ} (hm : ∀ i, (μ i).real Set.univ ≤ M) :
    ∃ (k : ℕ → ℕ) (ν : Measure (Space d)), StrictMono k ∧ vague (μ ∘ k) ν := by
  let X := OnePoint (Space d)
  let e := onePointEquivSphereOfFinrankEq (V := Space d) (ι := Fin (d.toNat+1)) (by simp)
  letI : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : MetrizableSpace X := e.isEmbedding.metrizableSpace
  have : SecondCountableTopology X := e.isEmbedding.secondCountableTopology
  let i : Space d → X := OnePoint.some
  have hi : MeasurableEmbedding i := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let P : ℕ → FiniteMeasure X := fun n => ⟨(μ n).map i, by have := hf n; infer_instance⟩
  have hmass (n : ℕ) : ((P n).mass : ℝ) ≤ M := by
    have he : ((P n).mass : ℝ≥0∞) = μ n Set.univ := by
      rw [FiniteMeasure.ennreal_mass]
      exact Measure.map_apply_of_aemeasurable hi.measurable.aemeasurable MeasurableSet.univ
    have h := hm n
    rw [measureReal_def,← he,ENNReal.coe_toReal] at h
    exact h
  obtain ⟨k,Q,hk,hQ⟩ := bounded_measures P hmass
  refine ⟨k,(Q : Measure X).comap i,hk,by infer_instance,fun f hc hs => ?_⟩
  obtain ⟨F,hF,hz⟩ := zero_extension hc hs
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hQ F
  have he : (∫ x, f x ∂(Q : Measure X).comap i) = ∫ x, F x ∂(Q : Measure X) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← hi.map_comap,hi.integral_map]
    simp only [i,hF]
  rw [he]
  refine h.congr fun n => ?_
  change (∫ x, F x ∂(μ (k n)).map i) = ∫ x, f x ∂μ (k n)
  rw [hi.integral_map]
  simp only [i,hF]

end Compact

end RoundDrop
