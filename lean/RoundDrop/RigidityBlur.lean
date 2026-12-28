-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityLimit

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {b m : Space d → ℂ} {M : ℝ}

def blur (b m : Space d → ℂ) (s : ℝ) (ξ : Space d) :=
  ∫ t, b t * m (ξ+s • t)

lemma blur_meas (hb : Measurable b) (hm : Measurable m) (s : ℝ) :
    Measurable (blur b m s) := by
  have he : Measurable (fun p : Space d × Space d => b p.2 * m (p.1+s • p.2)) := by
    fun_prop
  exact he.stronglyMeasurable.integral_prod_right'.measurable

lemma blur_int (hi : Integrable b volume) (hm : Measurable m) (hM : ∀ ξ, ‖m ξ‖ ≤ M)
    (s : ℝ) (ξ : Space d) : Integrable (fun t => b t * m (ξ+s • t)) volume := by
  refine (hi.norm.mul_const M).mono' (hi.aestronglyMeasurable.mul
    (hm.comp (show Measurable (fun t => ξ+s • t) by fun_prop)).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun t => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))

lemma blur_bound (hi : Integrable b volume) (hM : ∀ ξ, ‖m ξ‖ ≤ M)
    (s : ℝ) (ξ : Space d) : ‖blur b m s ξ‖ ≤ (∫ t, ‖b t‖) * M := by
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun t => norm_nonneg _) (hi.norm.mul_const M) ?_)
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

lemma blur_prod (hb : Measurable b) (hi : Integrable b volume)
    (hm : Measurable m) (hj : Integrable m volume) (s : ℝ) :
    Integrable (fun p : Space d × Space d => b p.2 * m (p.1+s • p.2)) (volume.prod volume) := by
  rw [integrable_prod_iff' (by fun_prop)]
  refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
  · have ht : Integrable (fun ξ => m (ξ+s • t)) volume :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hj).comp_measurePreserving
        (measurePreserving_add_right volume (s • t)))
    exact ht.const_mul (b t)
  · have he (t : Space d) : (∫ ξ, ‖b t * m (ξ+s • t)‖) = ‖b t‖ * ∫ y, ‖m y‖ := by
      simp only [norm_mul,integral_const_mul]
      rw [integral_add_right_eq_self (fun y => ‖m y‖) (s • t)]
    simp only [he]
    exact hi.norm.mul_const _

/-- Smoothing in frequency cuts off the inverse kernel exactly. -/
lemma blur_inverse (hb : Measurable b) (hi : Integrable b volume)
    (hm : Measurable m) (hj : Integrable m volume) (s : ℝ) (y : Space d) :
    𝓕⁻ (blur b m s) y = 𝓕 b (s • y) * 𝓕⁻ m y := by
  let c := fun ξ : Space d => Complex.exp (↑(2*Real.pi*⟪ξ,y⟫_ℝ) * Complex.I)
  have hc : Continuous c := by unfold c; fun_prop
  let g := fun ξ t => c ξ * (b t * m (ξ+s • t))
  have hg : Integrable (Function.uncurry g) (volume.prod volume) := by
    have ht := blur_prod hb hi hm hj s
    refine ht.norm.mono' ((hc.comp continuous_fst).aestronglyMeasurable.mul ht.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun p => by
      simp only [Function.uncurry,g,c,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  rw [Real.fourierInv_eq',Real.fourier_eq']
  simp only [smul_eq_mul,blur,← integral_const_mul,← integral_mul_const]
  change (∫ ξ, ∫ t, g ξ t) = _
  rw [integral_integral_swap hg]
  apply integral_congr_ae
  filter_upwards with t
  rw [Real.fourierInv_eq', ← integral_const_mul,
    ← integral_add_right_eq_self (fun ξ =>
      (Complex.exp (↑(-2 * Real.pi * ⟪t,s • y⟫_ℝ) * Complex.I) * b t) *
        (Complex.exp (↑(2 * Real.pi * ⟪ξ,y⟫_ℝ) * Complex.I) • m ξ)) (s • t)]
  apply integral_congr_ae
  filter_upwards with ξ
  have he : c ξ = Complex.exp (↑(-2 * Real.pi * ⟪t,s • y⟫_ℝ) * Complex.I) *
      Complex.exp (↑(2 * Real.pi * ⟪ξ+s • t,y⟫_ℝ) * Complex.I) := by
    rw [← Complex.exp_add,inner_add_left,real_inner_smul_left,real_inner_smul_right]
    unfold c
    congr 1
    push_cast
    ring
  simp only [g,he,smul_eq_mul]
  ring

end Rigidity
end RoundDrop
