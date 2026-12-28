-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OptimalBalls.LocalKernel

@[expose] public section
noncomputable section
namespace RoundDrop.Temperature

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open OptimalBalls
variable {d : ℕ} {θ r : ℝ}

def unitScale (θ : ℝ) := max 1 (Real.sqrt θ)

lemma normed (h : 0 < θ) : θ / unitScale θ ^ 2 ∈ Set.Ioc (0:ℝ) 1 := by
  have hr : 0 < unitScale θ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact (Real.sq_sqrt h.le).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)

lemma kin_scale (r : ℝ) (ξ : E d) : kin (r • ξ) = r^2 * kin ξ := by
  unfold kin
  rw [norm_smul,Real.norm_eq_abs,mul_pow,mul_pow (|r|),sq_abs]
  ring

lemma plus_scale (hr : 0 < r) (ξ : E d) :
    gPlus θ (r • ξ) = r * gPlus (θ / r^2) ξ := by
  unfold gPlus
  rw [kin_scale,show r^2 * kin ξ - θ = r^2 * (kin ξ - θ / r^2) by
    rw [mul_sub,mul_div_cancel₀ _ (by positivity)]]
  rw [← mul_zero (r^2),← mul_max_of_nonneg _ _ (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le,mul_zero]

lemma minus_scale (hr : 0 < r) (ξ : E d) :
    gMinus θ (r • ξ) = r * gMinus (θ / r^2) ξ := by
  unfold gMinus
  rw [kin_scale,show θ - r^2 * kin ξ = r^2 * (θ / r^2 - kin ξ) by
    rw [mul_sub,mul_div_cancel₀ _ (by positivity)]]
  rw [← mul_zero (r^2),← mul_max_of_nonneg _ _ (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le,mul_zero]

lemma pull {F G : E d → ℝ} {A : ℝ} (hr : 0 < r)
    (hi : Integrable G volume) (h : (∫ ξ, G ξ) ≤ A)
    (he : ∀ ξ, F (r • ξ) = r^2 * G ξ) :
    Integrable F volume ∧ (∫ ξ, F ξ) ≤ r^d * r^2 * A := by
  have he' : (fun ξ => F (r • ξ)) = fun ξ => r^2 * G ξ := funext he
  refine ⟨(integrable_comp_smul_iff volume F hr.ne').mp (he'.symm ▸ hi.const_mul _),?_⟩
  have ht := Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le)
  rw [finrank_euclideanSpace_fin,smul_eq_mul,he',integral_const_mul] at ht
  rw [mul_assoc,← inv_mul_le_iff₀ (pow_pos hr d),← ht]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma weight_scale {M : E d → ℝ} {A : ℝ} (hr : 1 ≤ r)
    (hn : ∀ ξ, 0 ≤ M ξ) (hi : Integrable (fun ξ => (1 + kin ξ) * M ξ) volume)
    (h : (∫ ξ, (1 + kin ξ) * M ξ) ≤ A) :
    Integrable (fun ξ => (1 + kin ξ) * M (r • ξ)) volume ∧
    (∫ ξ, (1 + kin ξ) * M (r • ξ)) ≤ A := by
  have hp := zero_lt_one.trans_le hr
  let F := fun ξ => (1 + kin ξ) * M ξ
  have hh := (integrable_comp_smul_iff volume F hp.ne').mpr hi
  have hc : Continuous (kin (d := d)) := by unfold kin; fun_prop
  have hm : AEStronglyMeasurable (fun ξ => M (r • ξ)) volume := by
    have hcont : Continuous (fun ξ : E d => 1 + kin (r • ξ)) :=
      continuous_const.add (hc.comp (continuous_const_smul r))
    refine (hh.aemeasurable.div hcont.aemeasurable).aestronglyMeasurable.congr ?_
    filter_upwards with ξ
    exact mul_div_cancel_left₀ _ (show 1 + kin (r • ξ) ≠ 0 by unfold kin; positivity)
  have hv (ξ) : 0 ≤ (1 + kin ξ) * M (r • ξ) := mul_nonneg
    (add_nonneg zero_le_one (sq_nonneg _)) (hn _)
  have hb (ξ) : (1 + kin ξ) * M (r • ξ) ≤ F (r • ξ) := by
    unfold F
    rw [kin_scale]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr))) (hn _)
  have ht : Integrable (fun ξ => (1 + kin ξ) * M (r • ξ)) volume :=
    hh.mono' ((continuous_const.add hc).aestronglyMeasurable.mul hm)
      (Eventually.of_forall fun ξ => (Real.norm_of_nonneg (hv ξ)).trans_le (hb ξ))
  refine ⟨ht,(integral_mono ht hh hb).trans ?_⟩
  rw [Measure.integral_comp_smul_of_nonneg volume F r (hR := hp.le),
    finrank_euclideanSpace_fin,smul_eq_mul]
  exact (mul_le_of_le_one_left (integral_nonneg fun ξ =>
    mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (hn ξ))
    (inv_le_one_of_one_le₀ (one_le_pow₀ hr))).trans h

theorem rescale_low (hd : 2 ≤ d) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : E d,
      Integrable (fun ξ : E d => (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2) ∧
      ∫ ξ : E d, (gMinus θ (ξ + q) - gMinus θ ξ) ^ 2 ≤ C * qWeight ((unitScale θ)⁻¹ • q) := by
  let r := unitScale θ
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C,hC,h⟩ := gMinus_multiplier hd
  refine ⟨r^d * r^2 * C,by positivity,fun q => ?_⟩
  obtain ⟨hi,he⟩ := h _ (normed hθ) (r⁻¹ • q)
  rw [mul_assoc (r^d * r^2)]
  refine pull hr hi he (fun ξ => ?_)
  rw [show r • ξ + q = r • (ξ + r⁻¹ • q) by rw [smul_add,smul_inv_smul₀ hr.ne'],
    minus_scale hr,minus_scale hr,← mul_sub,mul_pow]

theorem rescale_high (hd : 2 ≤ d) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : E d) (M : E d → ℝ) (A : ℝ),
      (∀ ξ, 0 ≤ M ξ) → (∀ ξ, M ξ ≤ A) → Integrable (fun ξ => (1 + kin ξ) * M ξ) →
      ∫ ξ, (1 + kin ξ) * M ξ ≤ A →
      Integrable (fun ξ : E d => (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ) ∧
      ∫ ξ : E d, (gPlus θ (ξ + q) - gPlus θ ξ) ^ 2 * M ξ ≤
        C * A * qWeight ((unitScale θ)⁻¹ • q) := by
  let r := unitScale θ
  have hr' : 1 ≤ r := le_max_left _ _
  have hr := zero_lt_one.trans_le hr'
  obtain ⟨C,hC,h⟩ := gPlus_multiplier hd
  refine ⟨r^d * r^2 * C,by positivity,fun q M A hn hb hm hl => ?_⟩
  obtain ⟨hv,ht⟩ := weight_scale hr' hn hm hl
  obtain ⟨hi,he⟩ := h _ (normed hθ) (r⁻¹ • q) (fun ξ => M (r • ξ)) A
    (fun ξ => hn _) (fun ξ => hb _) hv ht
  rw [mul_assoc (r^d * r^2),mul_assoc (r^d * r^2)]
  refine pull hr hi he (fun ξ => ?_)
  rw [show r • ξ + q = r • (ξ + r⁻¹ • q) by rw [smul_add,smul_inv_smul₀ hr.ne'],
    plus_scale hr,plus_scale hr,← mul_sub,mul_pow,mul_assoc]

end RoundDrop.Temperature
