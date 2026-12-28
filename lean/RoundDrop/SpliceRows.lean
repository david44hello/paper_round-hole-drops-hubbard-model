-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceBasis
public import RoundDrop.Core
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ContinuousLinearMap

abbrev Row (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] Spinor

def sq (A : Row E) := ∑ a : Fin 2, ‖A.adjoint (EuclideanSpace.single a 1)‖^2

lemma row_sq (b : Axes E) (A : Row E) :
    HasSum (fun i => ‖A (b.vec i)‖^2) (sq A) := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  refine hasSum_sum fun a _ => ?_
  simpa only [ContinuousLinearMap.adjoint_inner_right,EuclideanSpace.inner_single_right,
    one_mul,RCLike.norm_conj] using b.parseval (A.adjoint (EuclideanSpace.single a 1))

lemma sq_le (A : Row E) : sq A ≤ 2 * ‖A‖^2 := by
  calc
    _ ≤ ∑ _ : Fin 2, ‖A‖^2 := by
      refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa using A.adjoint.le_opNorm (EuclideanSpace.single a 1)
    _ = _ := by simp

variable {A : Space d → Row E}

omit [CompleteSpace E] in
lemma row_eval (h : MemLp A 2 volume) (c : E) :
    MemLp (fun x => A x c) 2 volume :=
  (ContinuousLinearMap.apply ℂ Spinor c).comp_memLp' h

lemma response_int (h : MemLp A 2 volume) {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    Integrable (fun x => (A x).adjoint (v x)) volume := by
  have hi := memLp_one_iff_integrable.mp (h.norm.mul hv.norm)
  have hc : Continuous (fun p : Row E × Spinor => p.1.adjoint p.2) :=
    (ContinuousLinearMap.adjoint.continuous.comp continuous_fst).clm_apply continuous_snd
  refine hi.mono' (hc.comp_aestronglyMeasurable
    (h.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)) ?_
  filter_upwards with x
  simpa using (A x).adjoint.le_opNorm (v x)

/-- The response of a (possibly continuous) family of spinors to one test. -/
def response (A : Space d → Row E) (v : Space d → Spinor) :=
  ∫ x, (A x).adjoint (v x)

lemma response_pair (h : MemLp A 2 volume) {v : Space d → Spinor} (hv : MemLp v 2 volume)
    (c : E) : ⟪c,response A v⟫_ℂ = ∫ x, ⟪A x c,v x⟫_ℂ := by
  rw [response,← integral_inner (response_int h hv)]
  simp only [ContinuousLinearMap.adjoint_inner_right]

def covariance (A : Space d → Row E) : E →L[ℂ] E :=
  ∫ x, (A x).adjoint.comp (A x)

lemma covariance_int (h : MemLp A 2 volume) :
    Integrable (fun x => (A x).adjoint.comp (A x)) volume := by
  have hc : Continuous (fun p : Row E => p.adjoint.comp p) :=
    ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id
  refine (h.integrable_norm_pow (p := 2) (by decide)).mono'
    (hc.comp_aestronglyMeasurable h.aestronglyMeasurable) ?_
  filter_upwards with x
  simpa [pow_two] using (A x).adjoint.opNorm_comp_le (A x)

lemma covariance_pair (h : MemLp A 2 volume) (b c : E) :
    ⟪b,covariance A c⟫_ℂ = ∫ x, ⟪A x b,A x c⟫_ℂ := by
  have he : covariance A c = response A (fun x => A x c) :=
    ((ContinuousLinearMap.apply ℂ E c).integral_comp_comm (covariance_int h)).symm
  rw [he,response_pair h (row_eval h c)]

lemma covariance_symm (h : MemLp A 2 volume) : (covariance A).IsSymmetric := by
  intro x y
  change ⟪covariance A x,y⟫_ℂ = ⟪x,covariance A y⟫_ℂ
  rw [← inner_conj_symm,covariance_pair h,covariance_pair h,← integral_conj]
  simp only [inner_conj_symm]

lemma covariance_compact (h : MemLp A 2 volume) : IsCompactOperator (covariance A) := by
  let K := compactOperator (RingHom.id ℂ) E E
  have : IsClosed (K : Set (E →L[ℂ] E)) := isClosed_setOfPred_isCompactOperator
  have he : K.mkQL (covariance A) = 0 := by
    rw [covariance,← K.mkQL.integral_comp_comm (covariance_int h)]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    exact (Submodule.Quotient.mk_eq_zero K).mpr
      ((isCompactOperator_of_locallyCompactSpace_dom (A x)).clm_comp (A x).adjoint)
  exact (Submodule.Quotient.mk_eq_zero K).mp he

lemma square_summable (b : Axes E) (h : MemLp A 2 volume) :
    Summable (fun i => ∫ x, ‖A x (b.vec i)‖^2) := by
  refine summable_of_sum_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (c := ∫ x, 2 * ‖A x‖^2) (fun S => ?_)
  have hi (i) (_ : i ∈ S) := (row_eval h (b.vec i)).integrable_norm_pow (p := 2) (by decide)
  rw [← integral_finsetSum S hi]
  refine integral_mono (integrable_finsetSum _ hi)
    ((h.integrable_norm_pow (p := 2) (by decide)).const_mul _) (fun x => ?_)
  have hh := row_sq b (A x)
  exact (hh.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans
    (hh.tsum_eq.trans_le (sq_le _))

end RoundDrop.Splice
