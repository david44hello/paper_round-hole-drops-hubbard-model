-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupRadii

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-- Only these properties of a smoothed window enter differentiation. -/
structure Test (f : Space d → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ y, 0 ≤ f y
  bound : ∀ y, f y ≤ 1

structure Fits (x : Space d) (s : ℝ) (f : Space d → ℝ) : Prop extends Test f where
  one : ∀ y ∈ innerBall x s, f y = 1
  off : ∀ y ∉ outer x s, f y = 0

variable {μ : Measure (Space d)} [IsFiniteMeasure μ]
  {x : Space d} {s : ℝ} {f g : Space d → ℝ}

omit [IsFiniteMeasure μ] in
lemma Test.mul (hf : Test f) (hg : Integrable g μ) :
    Integrable (fun y => g y * f y) μ :=
  hg.mul_bdd (c := 1) hf.meas.aestronglyMeasurable (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg y)]
    exact hf.bound y)

lemma Test.integrable (hf : Test f) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Integrable f μ := by
  simpa using hf.mul (integrable_const (μ := μ) (1:ℝ))

lemma Test.integral_le (hf : Test f) {A : Set (Space d)}
    (hA : MeasurableSet A) (hoff : ∀ y ∉ A, f y = 0) :
    (∫ y, f y ∂μ) ≤ μ.real A := by
  rw [← integral_indicator_one hA]
  apply integral_mono (hf.integrable μ) ((integrable_const (1:ℝ)).indicator hA)
  intro y
  by_cases hy : y ∈ A
  · simpa [hy] using hf.bound y
  simp [hy, hoff y hy]

private lemma neg_bound (hf : Fits x s f) (hg : Integrable g μ) (hneg : g x < 0) :
    (∫ y, g y * f y ∂μ) ≤ μ.real (innerBall x s) * g x +
      ∫ y in outer x s, ‖g y - g x‖ ∂μ := by
  have hi : MeasurableSet (innerBall x s) := measurableSet_closedBall
  have ho : MeasurableSet (outer x s) := measurableSet_closedBall
  have h₁ := (integrable_const (μ := μ) (g x)).indicator hi
  have h₂ := (hg.sub' (integrable_const (g x))).norm.indicator ho
  rw [← smul_eq_mul, ← integral_indicator_const _ hi, ← integral_indicator ho,
    ← integral_add h₁ h₂]
  apply integral_mono (hf.toTest.mul hg) (h₁.add h₂)
  intro y
  change g y * f y ≤ (innerBall x s).indicator (fun _ => g x) y +
    (outer x s).indicator (fun z => ‖g z - g x‖) y
  refine le_trans (b := g x * f y + (g y - g x) * f y) (by apply le_of_eq; ring)
    (add_le_add ?_ ?_)
  · by_cases hy : y ∈ innerBall x s
    · simp [hy, hf.one y hy]
    simpa [hy] using mul_nonpos_of_nonpos_of_nonneg hneg.le (hf.nonneg y)
  · by_cases hy : y ∈ outer x s
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hf.nonneg y)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (hf.bound y))
    simp [hy, hf.off y hy]

/-- Arbitrarily small relative losses are sufficient. The window may
depend on the point, the tolerance and the scale. -/
theorem ae_nonneg_of_windows (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ f, Fits x s f ∧ -(ε * μ.real (outer x s)) ≤ ∫ y, g y * f y ∂μ) :
    ∀ᵐ x ∂μ, 0 ≤ g x := by
  filter_upwards [h, good_scales μ,
    (Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hg.locallyIntegrable]
    with x hw hs ht
  by_contra! hn
  let ε := -g x / 4096
  have he : 0 < ε := by unfold ε; linarith
  have ht' := (ht.comp (outer_tendsto μ x)).eventually_lt_const he
  obtain ⟨r, ⟨hp, hgood⟩, ⟨φ,hφ,hl⟩, hav⟩ :=
    (hs.and_eventually ((hw ε he).and ht')).exists
  have hu := neg_bound hφ hg hn
  simp only [Function.comp_apply, setAverage_eq, smul_eq_mul] at hav
  have he' := (inv_mul_lt_iff₀ hp).mp hav
  unfold ε at hl he'
  nlinarith [mul_le_mul_of_nonpos_right hgood hn.le, mul_neg_of_pos_of_neg hp hn]

/-- A common reference measure, including the perimeter so that we need
no absolute continuity assertion about the geometric compactness step. -/
def ref (p : LimitData d) := p.μ₁ + p.μ₂ + p.β

variable (p : LimitData d)

instance [IsFiniteMeasure p.μ₁] [IsFiniteMeasure p.μ₂] [IsFiniteMeasure p.β] :
    IsFiniteMeasure (ref p) := by unfold ref; infer_instance

lemma beta_le : p.β ≤ ref p := Measure.le_add_left le_rfl

def residual (y : Space d) : ℝ :=
  (p.μ₁.rnDeriv (ref p) y).toReal - (1-alpha d) * (p.μ₂.rnDeriv (ref p) y).toReal -
    sigma d * (p.β.rnDeriv (ref p) y).toReal

variable [IsFiniteMeasure p.μ₁] [IsFiniteMeasure p.μ₂] [IsFiniteMeasure p.β]

omit [IsFiniteMeasure p.μ₁] [IsFiniteMeasure p.μ₂] [IsFiniteMeasure p.β] in
private lemma rn_int (ρ : Measure (Space d)) [IsFiniteMeasure ρ] :
    Integrable (fun y => (ρ.rnDeriv (ref p) y).toReal) (ref p) :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

lemma residual_int : Integrable (residual p) (ref p) :=
  ((rn_int p p.μ₁).sub ((rn_int p p.μ₂).const_mul _)).sub ((rn_int p p.β).const_mul _)

omit [IsFiniteMeasure p.μ₁] [IsFiniteMeasure p.μ₂] [IsFiniteMeasure p.β] in
private lemma change_measure {ρ : Measure (Space d)} [IsFiniteMeasure ρ]
    (h : ρ ≪ μ) (φ : Space d → ℝ) :
    (∫ y, (ρ.rnDeriv μ y).toReal * φ y ∂μ) = ∫ y, φ y ∂ρ := by
  have : ρ.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  exact integral_toReal_rnDeriv_mul h

lemma residual_action (hf : Test f) :
    (∫ y, residual p y * f y ∂ref p) = p.action f - sigma d * ∫ y, f y ∂p.β := by
  have h₁ : p.μ₁ ≪ ref p := (rfl.absolutelyContinuous.add_right _).add_right _
  have h₂ : p.μ₂ ≪ ref p := (rfl.absolutelyContinuous.add_right' _).add_right _
  have hi := hf.mul (rn_int p p.μ₁)
  have hj := (hf.mul (rn_int p p.μ₂)).const_mul (1-alpha d)
  have hk := (hf.mul (rn_int p p.β)).const_mul (sigma d)
  simp only [residual, show ∀ a b c e : ℝ, (a - (1-alpha d)*b - sigma d*c)*e =
    a*e - (1-alpha d)*(b*e) - sigma d*(c*e) by intros; ring]
  rw [integral_sub (hi.sub' hj) hk, integral_sub hi hj, integral_const_mul, integral_const_mul,
    change_measure h₁ f, change_measure h₂ f, change_measure (beta_le p).absolutelyContinuous f]
  rfl

/-- A local-to-global criterion for the signed action in Proposition 5.2. -/
theorem dominates_of_windows
    (h : ∀ᵐ x ∂ref p, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ f, Fits x s f ∧
        sigma d * (∫ y, f y ∂p.β) - ε * (ref p).real (outer x s) ≤ p.action f) :
    p.Dominates := by
  have hpos : ∀ᵐ x ∂ref p, 0 ≤ residual p x := by
    apply ae_nonneg_of_windows (residual_int p)
    filter_upwards [h] with x hx
    intro ε he
    filter_upwards [hx ε he] with s hs
    obtain ⟨φ, hφ, hl⟩ := hs
    exact ⟨φ, hφ, by rw [residual_action p hφ.toTest]; linarith⟩
  intro A hA
  have ht : Test (A.indicator (fun _ => (1:ℝ))) := by
    refine ⟨measurable_const.indicator hA, ?_, ?_⟩ <;>
      intro y <;> by_cases hy : y ∈ A <;> simp [hy]
  have hn : 0 ≤ ∫ y, residual p y * A.indicator (fun _ => (1:ℝ)) y ∂ref p :=
    integral_nonneg_of_ae (hpos.mono fun y hy => mul_nonneg hy (ht.nonneg y))
  rw [residual_action p ht, LimitData.action] at hn
  simpa only [integral_indicator_const _ hA, smul_eq_mul, mul_one, sub_nonneg] using hn

end RoundDrop.Blowup
