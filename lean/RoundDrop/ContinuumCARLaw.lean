-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ContinuumCARBound

@[expose] public section
noncomputable section
namespace RoundDrop.Fermions.Continuum

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X} [SigmaFinite μ] {n : ℕ}

/-! Transfer the norm estimate to the position law in `Fluctuation`.
All operations on representatives preserve almost-everywhere equality,
including the partial trace. -/

variable {f : (Fin (n+1) → X) → H} {ψ : Wave μ H (n+1)}
  {e : Fin (n+1) → Lp ℂ 2 μ} {η : ℝ}

omit [InnerProductSpace ℂ H] in
lemma anti_of_ae (hψ : ⇑ψ =ᵐ[product μ (n+1)] f) (ha : Antisymmetric μ f) :
    Antisymmetric μ ψ := by
  intro i k hik
  filter_upwards [hψ, (swap_mp μ i k).quasiMeasurePreserving.ae hψ, ha i k hik] with x hx hy hz
  rw [hx, hy, hz]

lemma inside_of_ae (hψ : ⇑ψ =ᵐ[product μ (n+1)] f) (e : Fin (n+1) → Lp ℂ 2 μ) :
    inside μ ψ e = inside μ f e := by
  have ht := (join_mp μ n).quasiMeasurePreserving.ae hψ
  have hu := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ht)
  unfold inside
  congr 1
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [hu] with y hy
  have heq : (∫ z, star (e i z) • ψ (Fin.cons z y) ∂μ) =
      ∫ z, star (e i z) • f (Fin.cons z y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hy] with z hz
    simp only [join_apply, Prod.fst_swap, Prod.snd_swap] at hz
    rw [hz]
  rw [heq]

lemma norm_of_ae (hψ : ⇑ψ =ᵐ[product μ (n+1)] f)
    (h1 : (∫ x, ‖f x‖ ^ 2 ∂product μ (n+1)) = 1) : ‖ψ‖ = 1 := by
  have heq : ‖ψ‖ ^ 2 = 1 := by
    rw [← int_sq, ← h1]
    apply integral_congr_ae
    filter_upwards [hψ] with x hx
    rw [hx]
  nlinarith [norm_nonneg ψ]

lemma rare_measurable (w : Weight X) (e : Fin (n+1) → Lp ℂ 2 μ) (η : ℝ) :
    MeasurableSet (rare μ e w.val η) := by
  have hm : Measurable (fun x : Fin (n+1) → X => ∑ i, w.val (x i)) :=
    Finset.measurable_fun_sum _ fun i _ => w.meas.comp (measurable_pi_apply i)
  exact measurableSet_le measurable_const (hm.sub measurable_const).abs

lemma chebyshev (w : Weight X) (e : Fin (n+1) → Lp ℂ 2 μ)
    (hf : MemLp f 2 (product μ (n+1))) (hψ : ⇑ψ =ᵐ[product μ (n+1)] f) (hη : 0 < η) :
    Real.sqrt (probability μ f (rare μ e w.val η)) ≤
      ‖w.deviation (expected μ e w.val) ψ‖ / (η * (n+1 : ℝ)) := by
  let A := rare μ e w.val η
  let g := w.deviation (expected μ e w.val) ψ
  have ht : 0 < η * (n+1 : ℝ) := by positivity
  rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity), mul_comm,
    probability, ← integral_const_mul, ← int_sq]
  refine le_trans ?_ (setIntegral_le_integral (s := A) (sq_int g)
    (Eventually.of_forall fun _ => sq_nonneg _))
  refine integral_mono_ae ((hf.norm.integrable_sq.const_mul _).restrict) (sq_int g).restrict ?_
  filter_upwards [ae_restrict_mem (rare_measurable w e η), ae_restrict_of_ae hψ,
    ae_restrict_of_ae (w.deviation_ae (expected μ e w.val) ψ)] with x hx hy hz
  change (η * (n+1 : ℝ)) ^ 2 * ‖f x‖ ^ 2 ≤ ‖w.deviation (expected μ e w.val) ψ x‖ ^ 2
  rw [hz, hy, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) 2

variable [CompleteSpace H]

/-- The two-radical probability estimate applies directly to the original
Hilbert-valued representative. -/
theorem fluctuation_sharp (hf : MemLp f 2 (product μ (n+1)))
    (h1 : (∫ x, ‖f x‖ ^ 2 ∂product μ (n+1)) = 1) (ha : Antisymmetric μ f)
    (he : Orthonormal ℂ e) (w : Weight X) (hη : 0 < η) :
    Real.sqrt (probability μ f (rare μ e w.val η)) ≤
      (Real.sqrt ((n+1 : ℝ) * ((n+1 : ℝ) - inside μ f e)) +
        Real.sqrt ((n+1 : ℝ) * ((n+1 : ℝ) - inside μ f e + 1))) / (η * (n+1 : ℝ)) := by
  let ψ : Wave μ H (n+1) := hf.toLp _
  have hψ : ⇑ψ =ᵐ[product μ (n+1)] f := hf.coeFn_toLp
  have h := deviation_bound w he (anti_of_ae hψ ha) (norm_of_ae hψ h1)
  rw [inside_of_ae hψ] at h
  exact (chebyshev w e hf hψ hη).trans (div_le_div_of_nonneg_right h (by positivity))

theorem fluctuation (μ : Measure X) [SigmaFinite μ] (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Fluctuation μ H := by
  intro n f hf h1 ha e he χ hχ hχr η hη k hk
  let w : Weight X := ⟨χ, hχ, hχr⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases h : (n+1 : ℝ) - inside μ f e ≤ (k : ℝ)
  · have hs := fluctuation_sharp hf h1 ha he w hη
    refine hs.trans (le_add_of_nonneg_of_le (Real.sqrt_nonneg _) ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hb : (n+1 : ℝ) * ((n+1 : ℝ) - inside μ f e + 1) ≤ (n+1 : ℝ) * (k+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hc : (n+1 : ℝ) * ((n+1 : ℝ) - inside μ f e) ≤ (n+1 : ℝ) * (k+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith only [Real.sqrt_le_sqrt hb, Real.sqrt_le_sqrt hc, hk']
  · have hp : probability μ f (rare μ e χ η) ≤ 1 := by
      rw [probability, ← h1]
      exact setIntegral_le_integral hf.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    have hb : (1 : ℝ) ≤ ((n+1 : ℝ) - inside μ f e) / k :=
      (one_le_div hk').mpr (le_of_not_ge h)
    exact (Real.sqrt_le_sqrt (hp.trans hb)).trans (le_add_of_nonneg_right (by positivity))

end RoundDrop.Fermions.Continuum
