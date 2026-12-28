-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SplicePlan

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open TopologicalSpace

theorem coeff_separable : SeparableSpace Coeff := by
  let S := Submodule.span ℂ (Set.range axisC)
  have h : IsSeparable (S : Set Coeff) := (Set.countable_range axisC).isSeparable.span
  apply isSeparable_univ_iff.mp
  refine h.closure.mono fun v _ => ?_
  refine isClosed_closure.mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v)
    (Eventually.of_forall fun I => subset_closure (Submodule.sum_mem S ?_))
  intro i _
  rw [show lp.single 2 i (v i) = v i • axisC i by
    rw [axisC,← lp.single_smul]; simp]
  exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))

theorem pair_separable : SeparableSpace (Pair Coeff Coeff) := by
  have : SeparableSpace Coeff := coeff_separable
  have : SecondCountableTopology Coeff := inferInstance
  infer_instance

lemma row_null {A : Row E} (h : ¬ 0 < sq A) (c : E) : A c = 0 := by
  have h₀ : sq A = 0 := le_antisymm (not_lt.mp h) (sq_pos _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => sq_nonneg ‖A.adjoint (EuclideanSpace.single a 1)‖)).mp h₀
  ext a
  have ha := norm_eq_zero.mp (sq_eq_zero_iff.mp (hz a (Finset.mem_univ _)))
  have hs := A.adjoint_inner_left c (EuclideanSpace.single a 1)
  rw [ha,inner_zero_left,EuclideanSpace.inner_single_left] at hs
  simpa using hs.symm

lemma row_comp_le {L : Line} {C : ℝ} (h : ‖L‖ ≤ C) (A : Row Coeff) :
    sq (L.comp A) ≤ C^2 * sq A := by
  have h₁ := row_sq standard (L.comp A)
  have h₂ := (row_sq standard A).mul_left (C^2)
  exact hasSum_le (fun i => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) 2) h₁ h₂

lemma continuous_sq : Continuous (sq (E := E)) := by
  refine continuous_finsetSum _ fun a _ => ?_
  exact (ContinuousLinearMap.adjoint.continuous.clm_apply continuous_const).norm.pow 2

lemma Frame.region_meas {F : Frame d E} (hf : F.Sobolev) :
    NullMeasurableSet F.occupied volume :=
  nullMeasurableSet_lt aemeasurable_const
    (continuous_sq.measurable.comp_aemeasurable hf.val.aemeasurable)

lemma Frame.rho_int {F : Frame d E} (hf : F.Sobolev) :
    Integrable F.rho volume := by
  refine ((hf.val.integrable_norm_pow (p := 2) (by decide)).const_mul (2:ℝ)).mono'
    (continuous_sq.comp_aestronglyMeasurable hf.val.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Frame.rho,Real.norm_of_nonneg (sq_pos _)]
  exact sq_le _

lemma Frame.projected {F : Frame d E} (hf : F.Sobolev)
    (ha : ∀ᵐ x ∂volume, ∀ c, line (F.n x) (F.A x c) = F.A x c) :
    ∀ᵐ x ∂volume, ∀ c, F.P x (F.A x c) = F.A x c := by
  filter_upwards [ha] with x hx c
  unfold Frame.P
  split
  · exact hx c
  · next h => rw [row_null (A := F.A x) h c,map_zero]

end RoundDrop.Splice
