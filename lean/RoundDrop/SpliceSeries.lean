-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceRealize
public import RoundDrop.FacesTrace
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

abbrev Coeff := lp (fun _ : ℕ => ℂ) 2
def axisC (i : ℕ) : Coeff := lp.single 2 i 1

lemma coeff_sq (c : Coeff) : HasSum (fun i => ‖c i‖^2) (‖c‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) c

def standard : Axes Coeff where
  vec := axisC
  length i := by simp [axisC,lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2)]
  perp i k h := by simp [axisC,lp.inner_single_left,lp.single_apply,h]
  parseval v := by simpa [axisC,lp.inner_single_left] using coeff_sq v

def column (i : ℕ) : Spinor →L[ℂ] Row Coeff :=
  ContinuousLinearMap.smulRightL ℂ Coeff Spinor (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i)

lemma column_apply (i : ℕ) (v : Spinor) (c : Coeff) : column i v c = c i • v := rfl

lemma sum_bound (f : ℕ → Spinor) (S : Finset ℕ) :
    ‖∑ i ∈ S, column i (f i)‖ ≤ Real.sqrt (∑ i ∈ S, ‖f i‖^2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro c
  simp only [sum_apply,column_apply]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul]
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),mul_comm _ (‖c‖^2)]
  refine (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖c i‖) (fun i => ‖f i‖)).trans ?_
  have h := coeff_sq c
  exact mul_le_mul_of_nonneg_right
    ((h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq) (by positivity)

def synthesis (f : ℕ → Spinor) := ∑' i, column i (f i)

lemma columns_summable {f : ℕ → Spinor} (h : Summable (fun i => ‖f i‖^2)) :
    Summable (fun i => column i (f i)) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp h (ε^2) (by positivity)
  refine ⟨S,fun T hT => (sum_bound f T).trans_lt ?_⟩
  exact (Real.sqrt_lt (by positivity) hε.le).mpr ((le_abs_self _).trans_lt (hS T hT))

lemma synthesis_single {f : ℕ → Spinor} (h : Summable (fun i => ‖f i‖^2)) (i : ℕ) :
    synthesis f (axisC i) = f i := by
  have h₁ := (ContinuousLinearMap.apply ℂ Spinor (axisC i)).hasSum (columns_summable h).hasSum
  have h₂ : HasSum (fun k => column k (f k) (axisC i)) (f i) := by
    convert hasSum_ite_eq i (f i) using 1
    funext k
    by_cases hk : k = i <;> simp [column_apply,axisC,lp.single_apply,hk]
  exact h₁.unique h₂

lemma synthesis_le {f : ℕ → Spinor} (h : Summable (fun i => ‖f i‖^2)) :
    ‖synthesis f‖^2 ≤ ∑' i, ‖f i‖^2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)]
  exact le_of_tendsto_of_tendsto (columns_summable h).hasSum.norm h.hasSum.sqrt
    (Eventually.of_forall fun S => sum_bound f S)

structure Square (f : ℕ → Space d → Spinor) : Prop where
  mem : ∀ i, MemLp (f i) 2 volume
  series : Summable (fun i => ∫ x, ‖f i x‖^2)

def rows (f : ℕ → Space d → Spinor) (x : Space d) := synthesis fun i => f i x

namespace Square
variable {f : ℕ → Space d → Spinor} (h : Square f)
include h

lemma pointwise : ∀ᵐ x ∂volume, Summable (fun i => ‖f i x‖^2) := by
  let g := fun i x => ‖f i x‖^2
  have he (i) : eLpNorm (g i) 1 volume = ENNReal.ofReal (∫ x, ‖f i x‖^2) := by
    have hi := (h.mem i).integrable_norm_pow (p := 2) (by decide)
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    simp [Real.enorm_eq_ofReal_abs]
  have hs : ∑' i, eLpNorm (g i) 1 volume ≠ ⊤ := by
    simp_rw [he]
    exact h.series.tsum_ofReal_ne_top
  simpa [g] using summable_norm_of_tsum_eLpNorm_ne_top (f := g) (p := 1) le_rfl hs

lemma single : ∀ᵐ x ∂volume, ∀ i, rows f x (axisC i) = f i x := by
  filter_upwards [h.pointwise] with x hx
  exact synthesis_single hx

lemma mem_rows : MemLp (rows f) 2 volume := by
  have hm : AEStronglyMeasurable (rows f) volume := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℕ))
      (f := fun S x => ∑ i ∈ S, column i (f i x)) (fun S => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum S fun i _ =>
        (column i).continuous.comp_aestronglyMeasurable (h.mem i).aestronglyMeasurable
    filter_upwards [h.pointwise] with x hx
    exact (columns_summable hx).hasSum
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hi := (Orbitals.positive_series (F := fun i x => ‖f i x‖^2)
    (fun i x => sq_nonneg _) (fun i => (h.mem i).integrable_norm_pow (p := 2) (by decide))
    h.series).1
  refine hi.mono' (hm.aemeasurable.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h.pointwise] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact synthesis_le hx

end Square

end RoundDrop.Splice
