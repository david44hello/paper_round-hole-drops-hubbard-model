-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Uniform
public import RoundDrop.Pure
public import RoundDrop.SeaTerm

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F : Tuple d j}

/-- The total occupation at a momentum is bounded by the volume of
the phase. Pointwise rank one removes the spin multiplicity. -/
theorem momentum_bound (hf : Competitor (whole d) F) (ξ : Space d) :
    (∑ i, ‖𝓕 (F.value i) ξ‖ ^ 2) ≤ volume.real (phase F) := by
  let e (x : Space d) := Complex.exp (-(↑(2 * Real.pi * ⟪x,ξ⟫_ℝ) : ℂ) * Complex.I)
  let g := (phase F).indicator e
  have he : Continuous e := by unfold e; fun_prop
  have he' (x : Space d) : ‖e x‖ = 1 := by simp [e,Complex.norm_exp]
  have hm := tuple_phase hf
  have hfin : volume (phase F) ≠ ⊤ := hf.2.1
  have hg : MemLp g 2 volume := by
    haveI : IsFiniteMeasure (volume.restrict (phase F)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    exact (memLp_indicator_iff_restrict hm).mpr ((memLp_const (1:ℝ)).mono'
      he.aestronglyMeasurable (Eventually.of_forall fun x => (he' x).le))
  have hgn : ∫ x, ‖g x‖^2 = volume.real (phase F) := by
    have hs : (fun x => ‖g x‖^2) = (phase F).indicator (fun _ => (1:ℝ)) := by
      funext x
      by_cases hx : x ∈ phase F <;> simp [g,hx,he']
    rw [hs, integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one]
  have hz (i : Fin j) : 𝓕 (F.value i) ξ = ∫ x, g x • F.value i x := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ phase F
    · simp [g, e, hx]
    · simp [zero_off_phase F hx]
  simp_rw [hz]
  exact (low_spin volume F.value (tupleL2 hf) (tupleOrtho hf) (project F)
    (tupleProjectedLp hf) (tupleProjection hf) (tupleTrace hf) g hg).trans_eq hgn

def lowWeight (d : Dim) (ξ : Space d) := max (kappaConst d - OptimalBalls.kin ξ) 0

lemma low_int (d : Dim) : Integrable (lowWeight d) volume := by
  have hc : Continuous (lowWeight d) := by unfold lowWeight OptimalBalls.kin; fun_prop
  have hm := kappaConst_pos d
  have he : lowWeight d = (band d (kappaConst d)).indicator (lowWeight d) := by
    funext x
    by_cases hx : x ∈ band d (kappaConst d)
    · rw [Set.indicator_of_mem hx]
    rw [Set.indicator_of_notMem hx,lowWeight,max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]
  rw [he]
  apply (integrable_indicator_iff (band_measurable d _)).mpr
  rw [band_eq hm]
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

def momentumCost (F : Tuple d j) (i : Fin j) (ξ : Space d) :=
  lowWeight d ξ * ‖𝓕 (F.value i) ξ‖ ^ 2

lemma low_control (hf : Competitor (whole d) F) :
    (∀ i, Integrable (momentumCost F i) volume) ∧
    (∑ i, ∫ ξ, momentumCost F i ξ) ≤
      OptimalBalls.seaEnergy d.toNat (kappaConst d) * volume.real (phase F) := by
  have ht := (low_int d).mul_const (volume.real (phase F))
  have hle (ξ : Space d) :
      ∑ i, momentumCost F i ξ ≤ lowWeight d ξ * volume.real (phase F) := by
    unfold momentumCost
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (momentum_bound hf ξ) (le_max_right _ _)
  have hn (i : Fin j) (ξ : Space d) : 0 ≤ momentumCost F i ξ :=
    mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hi (i : Fin j) : Integrable (momentumCost F i) volume := by
    have hc : Continuous (𝓕 (F.value i)) :=
      VectorFourier.fourierIntegral_continuous (L := innerₗ (Space d)) Real.continuous_fourierChar
        continuous_inner (tupleL1 hf i)
    refine ht.mono' ((low_int d).aestronglyMeasurable.mul (hc.norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (hn i ξ)]
    exact (Finset.single_le_sum (fun k _ => hn k ξ) (Finset.mem_univ i)).trans (hle ξ)
  refine ⟨hi, ?_⟩
  rw [← integral_finsetSum _ fun i _ => hi i]
  have h := integral_mono (integrable_finsetSum _ fun i _ => hi i) ht hle
  rw [integral_mul_const] at h
  exact h

end RoundDrop
