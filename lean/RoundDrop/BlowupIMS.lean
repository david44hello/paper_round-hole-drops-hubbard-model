-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupAverage
public import RoundDrop.Identity

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

open HubbardRegion.Variation HubbardRegion.Closure HubbardRegion.Contact

variable {j : ℕ} {F : Tuple d j} {φ : Space d → ℝ} {K : NNReal}

def gradSq (φ : Space d → ℝ) := gradientSq d (fun a => dAxis a φ)

lemma grad_bound (h : LipschitzWith K φ) (x : Space d) :
    gradSq φ x ≤ d.toNat * (K:ℝ)^2 := by
  calc
    _ ≤ ∑ _a : Fin d.toNat, (K:ℝ)^2 := by
      unfold gradSq gradientSq
      apply Finset.sum_le_sum
      intro a _
      have h1 : ‖dAxis a φ x‖ ≤ (K:ℝ) := by
        apply ((fderiv ℝ φ x).le_opNorm (axis a)).trans
        simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := by simp

lemma grad_nonneg (φ : Space d → ℝ) (x : Space d) : 0 ≤ gradSq φ x := by
  unfold gradSq gradientSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma grad_int (hf : Competitor (whole d) F) (h : LipschitzWith K φ) :
    Integrable (fun x => gradSq φ x * density F x) volume := by
  have hm : Measurable (gradSq φ) := by
    unfold gradSq gradientSq dAxis
    exact Finset.measurable_fun_sum _ fun a _ => (measurable_fderiv_apply_const ℝ φ (axis a)).pow_const 2
  exact (tuple_integrable hf).bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (grad_nonneg φ x)).trans_le (grad_bound h x))

lemma dAxis_sq {x : Space d} (h : DifferentiableAt ℝ φ x) (a : Fin d.toNat) :
    dAxis a (fun y => φ y ^ 2) x = 2 * φ x * dAxis a φ x := by
  have hd := (h.hasFDerivAt.mul h.hasFDerivAt).fderiv
  unfold dAxis
  rw [show (fun y => φ y ^ 2) = φ * φ by funext y; simp [sq], hd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma fixed_expansion {x : Space d} (h : DifferentiableAt ℝ φ x)
    (hx : ∀ i, project F x (F.value i x) = F.value i x) :
    fixedK F (RoundDrop.tested F φ) x =
      mixedK F (RoundDrop.tested F (fun y => φ y ^ 2)) x + gradSq φ x * density F x := by
  unfold fixedK mixedK RoundDrop.tested gradSq gradientSq density
  simp only [weighted, square_identity _ _ _ _ (hx _), Finset.sum_add_distrib, dAxis_sq h]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]

/-- The exact localization identity for the Lipschitz cutoffs used in
the joining comparison. The projection in cutoffEnergy is that of the
original state, including where the cutoff vanishes. -/
theorem cutoff_identity (hj : 1 ≤ j) (hf : Minimizes (whole d) F)
    (h : LipschitzWith K φ) (hb : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1) :
    (pureState F).cutoffEnergy φ =
      (pureState F).localEnergy (fun y => φ y ^ 2) + ∫ x, gradSq φ x * density F x := by
  let E := fun x => fixedK F (RoundDrop.tested F φ) x -
      kappaConst d * φ x ^ 2 * density F x + aCost d * φ x ^ 2 *
        (phase F).indicator (fun _ => 1) x
  have eq : (pureState F).cutoffEnergy φ = ∫ x, E x := by
    apply integral_congr_ae
    filter_upwards [pure_project hf.1] with x hx
    simp only [E, fixedK, RoundDrop.tested, weighted, Closure.Q, pure_rho, pure_region,
      pure_sum, pure_grad, pure_value, hx, add_comm (dAxis _ _ _ • _)]
  have hi : Integrable E volume := by
    have hk : Integrable (fixedK F (RoundDrop.tested F φ)) volume :=
      fixedK_integrable hf.1.1.1 (lip_weight hj hf h)
    have ha : Integrable ((phase F).indicator (fun _ => (1:ℝ))) volume :=
      (integrable_indicator_iff₀ (tuple_phase hf.1)).mpr (integrableOn_const hf.1.2.1)
    have hs (a : ℝ) (x : Space d) : ‖a * φ x ^ 2‖ ≤ ‖a‖ := by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hb x).1 (hb x).2)
    have hm (a : ℝ) : Continuous (fun x => a * φ x ^ 2) :=
      continuous_const.mul (h.continuous.pow 2)
    exact (hk.sub' ((tuple_integrable hf.1).bdd_mul (hm (kappaConst d)).aestronglyMeasurable
      (ae_of_all _ (hs _)))).add (ha.bdd_mul (hm (aCost d)).aestronglyMeasurable (ae_of_all _ (hs _)))
  rw [eq, ← sub_eq_iff_eq_add, ← integral_sub hi (grad_int hf.1 h)]
  apply integral_congr_ae
  filter_upwards [fixed_value hf.1.1, h.ae_differentiableAt, pure_kinetic hf.1] with x hx hd hk
  simp only [E, fixed_expansion hd hx, mixed_expansion hx, Orbitals.localExcess, hk, pure_rho,
    pure_region, Orbitals.halfSlope, pure_sum, pure_value, pure_grad]
  ring

end RoundDrop.Blowup
