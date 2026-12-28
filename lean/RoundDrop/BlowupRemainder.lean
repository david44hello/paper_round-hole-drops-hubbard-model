-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupTest

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

open HubbardSurface.Sec1
variable {j : ℕ} {F : Tuple d j} {c C : ℝ}

lemma slope_bound (F : Tuple d j) (x : Space d) :
    (∑ a, |(pureState F).halfSlope a x|) ≤ rawGradient F x + d.toNat * density F x := by
  have he : (d.toNat : ℝ) * density F x = ∑ _a : Fin d.toNat, density F x := by simp
  rw [he, rawGradient, Finset.sum_comm (f := fun i a => ‖F.grad i a x‖^2), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  simp only [Orbitals.halfSlope, pure_sum, pure_value, pure_grad, density, ← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← RCLike.re_to_complex, ← Closure.inner_re]
  apply (abs_real_inner_le_norm _ _).trans
  nlinarith [sq_nonneg (‖F.value i x‖ - ‖F.grad i a x‖),
    sq_nonneg ‖F.grad i a x‖, sq_nonneg ‖F.value i x‖]

def majorant (F : Tuple d j) (x : Space d) :=
  (1 + 2 / alpha d) * ((pureState F).localExcess x + kappaConst d * density F x) +
    (kappaConst d + d.toNat) * density F x

lemma majorant_le (hf : Competitor (whole d) F) : ∀ᵐ x ∂volume,
    |(pureState F).localExcess x| + (∑ a, |(pureState F).halfSlope a x|) ≤ majorant F x := by
  filter_upwards [pure_kinetic hf] with x hx
  have hp : kineticDensity F x ≤ (pureState F).localExcess x + kappaConst d * density F x := by
    rw [Orbitals.localExcess, pure_rho, hx]
    have hh : 0 ≤ aCost d * (pureState F).occupied.indicator (fun _ => (1:ℝ)) x :=
      mul_nonneg (exchangeDensity_pos d).le (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    linarith
  have hraw : rawGradient F x ≤ 2 / alpha d *
      ((pureState F).localExcess x + kappaConst d * density F x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (alpha_pos d)]
    linarith only [raw_coercive F x, hp]
  have ha : |(pureState F).localExcess x| ≤
      (pureState F).localExcess x + 2 * kappaConst d * density F x := by
    rw [abs_le]
    constructor <;> linarith [kineticDensity_nonneg F x,
      mul_nonneg (kappaConst_pos d).le (density_nonneg F x)]
  unfold majorant
  linarith only [ha,hraw,slope_bound F x]

def totalFactor (d : Dim) (C : ℝ) :=
  (1+2/alpha d)*(kappaConst d+C) + (kappaConst d+d.toNat)

lemma majorant_mass (hb : Size.Bounds d c C) (hj : 1 ≤ j) (hf : Minimizes (whole d) F) :
    Integrable (majorant F) volume ∧ (∫ x, majorant F x) ≤ totalFactor d C * j := by
  have hi := local_int hf.1
  have hk := (tuple_integrable hf.1).const_mul (kappaConst d)
  have hsum : Integrable (fun x => (pureState F).localExcess x + kappaConst d * density F x)
      volume := hi.add hk
  have h₁ := hsum.const_mul (1+2/alpha d)
  have h₂ := (tuple_integrable hf.1).const_mul (kappaConst d+d.toNat)
  refine ⟨h₁.add h₂, ?_⟩
  unfold majorant
  rw [integral_add h₁ h₂, integral_const_mul, integral_add hi hk, integral_const_mul,
    integral_const_mul, mass_tuple hf.1, ← Orbitals.excess, pure_excess hf, sub_add_cancel,
    totalFactor, add_mul (_ * _) _ (j:ℝ), mul_assoc]
  have he : energyAt d j ≤ kappaConst d * j + C * surfaceScale d j := hb.high j hj
  have hC := hb.pos.trans hb.large
  have ha := alpha_pos d
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hj) (power_lt d).le) hC.le))

/-- A C¹ error measured in physical coordinates costs at most a fixed
multiple of its size times the number of occupied orbitals. -/
theorem remainder_bound (hb : Size.Bounds d c C) (hj : 1 ≤ j)
    (hf : Minimizes (whole d) F) {g : Space d → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ x, |g x| ≤ ε ∧ ∀ a, |dAxis a g x| ≤ ε) :
    |(pureState F).localEnergy g| ≤ ε * (totalFactor d C * j) := by
  obtain ⟨hi,hu⟩ := majorant_mass hb hj hf
  rw [← Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu hε.le)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul ε)
  filter_upwards [majorant_le hf.1] with x hx
  rw [Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx hε.le)
  rw [mul_add, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg x).1 (abs_nonneg _)
  · exact Finset.sum_le_sum fun a _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hg x).2 a) (abs_nonneg _)

def integrand (F : Tuple d j) (f : Space d → ℝ) (x : Space d) :=
  f x * (pureState F).localExcess x + ∑ a, dAxis a f x * (pureState F).halfSlope a x

def Smooth (f : Space d → ℝ) := ContDiff ℝ ∞ f ∧ HasCompactSupport f

lemma int_test (hf : Competitor (whole d) F) {f : Space d → ℝ} (h : Smooth f) :
    Integrable (integrand F f) volume := by
  have hi := (local_int hf).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    h.1.continuous h.2
  have ha (a) := (slope_int hf a).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    ((h.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis a)))
    (h.2.fderiv_apply ℝ (axis a))
  exact hi.add (integrable_finsetSum _ fun a _ => ha a)

lemma Smooth.pull {f : Space d → ℝ} (h : Smooth f) (hj : 1 ≤ j) (b : Space d) :
    Smooth (fun x => f (scaledPoint j b x)) := by
  refine ⟨h.1.comp (show ContDiff ℝ ∞ (scaledPoint j b) by unfold scaledPoint; fun_prop),?_⟩
  exact (h.2.comp_homeomorph (Homeomorph.smulOfNeZero (stretch d j)⁻¹
    (inv_ne_zero (stretch_pos d hj).ne'))).comp_homeomorph (Homeomorph.subRight b)

lemma test_split (hf : Competitor (whole d) F) (L : ℝ) {f g h : Space d → ℝ}
    (h₁ : Smooth f) (h₂ : Smooth g) (h₃ : Smooth h) :
    (pureState F).localEnergy (fun x => L * f x + g x + h x) =
      L * (pureState F).localEnergy f + (pureState F).localEnergy g +
        (pureState F).localEnergy h := by
  have hi := (int_test hf h₁).const_mul L
  have hj := int_test hf h₂
  have hk := int_test hf h₃
  change _ = L * (∫ x, integrand F f x) + (∫ x, integrand F g x) + ∫ x, integrand F h x
  rw [← integral_const_mul, ← integral_add' hi hj, ← integral_add (hi.add hj) hk]
  apply integral_congr_ae
  filter_upwards with x
  have df := h₁.1.differentiable (by simp) x
  have dg := h₂.1.differentiable (by simp) x
  have dh := h₃.1.differentiable (by simp) x
  have der (a) : dAxis a (fun y => L * f y + g y + h y) x =
      L * dAxis a f x + dAxis a g x + dAxis a h x := by
    unfold dAxis
    have hfg : DifferentiableAt ℝ (fun y => L * f y + g y) x := (df.const_mul L).add dg
    rw [fderiv_fun_add hfg dh, fderiv_fun_add (df.const_mul L) dg,
      fderiv_const_mul df]
    simp
  simp only [integrand, Pi.add_apply, der, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end RoundDrop.Blowup
