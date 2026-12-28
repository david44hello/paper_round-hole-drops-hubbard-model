-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- L¹ distance to a uniform region is reduced to an upper bound on density. -/
theorem mass_comparison {X : Type} [MeasurableSpace X] (μ : Measure X)
    (A : Set X) (hA : NullMeasurableSet A μ) (hfin : μ A ≠ ⊤)
    (ρ h : X → ℝ) (hρ : Integrable ρ μ) (hi : Integrable h μ)
    (hzero : ∀ᵐ x ∂μ, x ∉ A → ρ x = 0)
    (hn : ∀ᵐ x ∂μ, 0 ≤ h x)
    (b c : ℝ) (hc : 0 ≤ c) (hdom : ∀ᵐ x ∂μ, ρ x ≤ b+c+h x) :
    (∫ x, |ρ x - A.indicator (fun _ => b) x| ∂μ) ≤
      b*μ.real A - (∫ x, ρ x ∂μ) +
        2*(c*μ.real A + ∫ x, h x ∂μ) := by
  have hb : Integrable (A.indicator (fun _ => b)) μ :=
    (integrable_indicator_iff₀ hA).mpr (integrableOn_const hfin)
  have hc_int : Integrable (A.indicator (fun _ => c)) μ :=
    (integrable_indicator_iff₀ hA).mpr (integrableOn_const hfin)
  have h_lhs : Integrable (fun x => |ρ x - A.indicator (fun _ => b) x|) μ := by
    have h1 : Integrable (fun x => ρ x - A.indicator (fun _ => b) x) μ := hρ.sub hb
    simpa only [Real.norm_eq_abs] using h1.norm
  have hsub : Integrable (fun x => A.indicator (fun _ => b) x - ρ x) μ := hb.sub hρ
  have hadd : Integrable (fun x => A.indicator (fun _ => c) x + h x) μ := hc_int.add hi
  have hmul : Integrable (fun x => 2 * (A.indicator (fun _ => c) x + h x)) μ := hadd.const_mul 2
  have h_rhs :
      Integrable (fun x => A.indicator (fun _ => b) x - ρ x +
        2 * (A.indicator (fun _ => c) x + h x)) μ := hsub.add hmul
  have hle : ∀ᵐ x ∂μ,
      |ρ x - A.indicator (fun _ => b) x| ≤
        A.indicator (fun _ => b) x - ρ x + 2 * (A.indicator (fun _ => c) x + h x) := by
    filter_upwards [hzero, hn, hdom] with x hx0 hxh hxdom
    by_cases hxA : x ∈ A
    · simp [hxA]
      rw [abs_le]
      constructor <;> linarith
    · simp [hxA, hx0 hxA]
      linarith
  have hint_b : ∫ x, A.indicator (fun _ => b) x ∂μ = b * μ.real A := by
    rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul]
    exact mul_comm _ _
  have hint_c : ∫ x, A.indicator (fun _ => c) x ∂μ = c * μ.real A := by
    rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul]
    exact mul_comm _ _
  calc
    ∫ x, |ρ x - A.indicator (fun _ => b) x| ∂μ
      ≤ ∫ x, (A.indicator (fun _ => b) x - ρ x +
          2 * (A.indicator (fun _ => c) x + h x)) ∂μ :=
        integral_mono_ae h_lhs h_rhs hle
    _ = b * μ.real A - (∫ x, ρ x ∂μ) + 2 * (c * μ.real A + ∫ x, h x ∂μ) := by
        rw [integral_add hsub hmul, integral_sub hb hρ, integral_const_mul,
          integral_add hc_int hi, hint_b, hint_c]

end RoundDrop
