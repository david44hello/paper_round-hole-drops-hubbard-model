-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Triple

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
namespace Compact
variable {d : Dim} {j : ℕ} {F : Tuple d j} {b : Space d} {c C : ℝ}

def budget (u : Orbitals d) := volume.real u.occupied + ∫ x, u.rho x + u.kineticAt x

def formError (u : Orbitals d) (f : Space d → ℝ) :=
  u.localEnergy f - ∫ x, f x * (u.D₁ x - (1-alpha d) * u.D₂ x)

/-- The translated, compactly supported single-test form of Lemma 5.1. -/
def FixedTest (d : Dim) : Prop :=
  ∀ f : Space d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∃ K : ℝ, 0 < K ∧
    ∀ L : ℝ, 2 ≤ L → ∀ b : Space d, ∀ u : Orbitals d, u.IsState →
      |formError u (fun x => f (L⁻¹ • (x-b)))| ≤ K * budget u * ((L^2)⁻¹ * Real.log L)

theorem budget_bound (hb : Size.Bounds d c C) :
    ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
      budget (pureState F) ≤ A * j := by
  have hC := hb.pos.trans hb.large
  have ha : 0 < aCost d := exchangeDensity_pos d
  have hk := kappaConst_pos d
  refine ⟨(kappaConst d+C)/aCost d + (1+(kappaConst d+C)),by positivity,fun j hj F hf => ?_⟩
  have he : energyAt d j ≤ (kappaConst d + C) * j := by
    rw [add_mul]
    refine (hb.high j hj).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC.le))
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast hj) (power_lt d).le
  have hu : kinetic (whole d) F + aCost d * volume.real (phase F) = energyAt d j := hf.2
  have hp : 0 ≤ kinetic (whole d) F := integral_nonneg (kineticDensity_nonneg F)
  have hv : volume.real (phase F) ≤ (kappaConst d+C)/aCost d * j := by
    rw [div_mul_eq_mul_div,le_div_iff₀' ha]
    exact (le_add_of_nonneg_left hp).trans (hu.trans_le he)
  have ht : Integrable (pureState F).kineticAt volume :=
    (show Integrable (kineticDensity F) volume from Ortho.integrable_cost hf.1.1.1).congr
      (pure_kinetic hf.1).symm
  rw [budget,pure_region,pure_rho,integral_add (tuple_integrable hf.1) ht,mass_tuple hf.1,
    integral_congr_ae (pure_kinetic hf.1),add_mul, add_mul,one_mul]
  refine add_le_add hv (add_le_add le_rfl ?_)
  have heq : kinetic (whole d) F = ∫ x, kineticDensity F x :=
    Direct.kinetic_eq Closure.chart_whole hf.1.1.1
  rw [← heq]
  exact (le_add_of_nonneg_right (mul_nonneg ha.le measureReal_nonneg)).trans (hu.trans_le he)

variable {N : ℕ → ℕ} {G : ∀ n, Tuple d (N n)} {y : ℕ → Space d}

theorem error_vanishes (hb : Size.Bounds d c C) (hL : FixedTest d)
    (ht : Tendsto N atTop atTop) (hj : ∀ i, 1 ≤ N i)
    (hf : ∀ i, Minimizes (whole d) (G i)) (y : ℕ → Space d)
    {f : Space d → ℝ} (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Tendsto (fun i => formError (pureState (G i))
      (fun x => f ((stretch d (N i))⁻¹ • (x-y i))) / surfaceScale d (N i)) atTop (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := hL f hc hs
  obtain ⟨A,_,hA⟩ := budget_bound hb
  have hr := (stretch_large d).comp ht
  have hl : Tendsto (fun i => K*A * (Real.log (stretch d (N i)) / stretch d (N i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr).const_mul (K*A)
  apply squeeze_zero_norm' _ hl
  filter_upwards [hr.eventually (eventually_ge_atTop 2)] with i hi
  let L := stretch d (N i)
  have h₂ : 2 ≤ L := hi
  have hp : 0 < L := stretch_pos d (hj i)
  have hlog := Real.log_nonneg (show 1 ≤ L by linarith)
  have hx := h L hi (y i) _ (state_of_min hb (hj i) (hf i)).1
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (scale_pos d (hj i)),div_le_iff₀ (scale_pos d (hj i))]
  refine hx.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hA _ (hj i) _ (hf i)) hK.le) (by positivity)).trans_eq ?_)
  have he : (N i : ℝ) = surfaceScale d (N i) * L := by
    rw [← stretch_power]
    unfold L
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide)]
    exact (scale_pow (Nat.cast_nonneg _) d).symm
  change K * (A * (N i : ℝ)) * ((L^2)⁻¹ * Real.log L) = K*A * (Real.log L / L) * surfaceScale d (N i)
  rw [he]
  field_simp

end Compact

end RoundDrop
