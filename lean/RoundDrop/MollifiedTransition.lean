-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.MollifiedCube

@[expose] public section
noncomputable section
namespace RoundDrop.Mollified

open RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable (θ : RoundDrop.Cutoff)

def step (r : ℝ) := θ.θ r ^ 2
def weight := deriv (step θ)

lemma step_smooth : ContDiff ℝ ∞ (step θ) := θ.smooth.pow 2

lemma weight_smooth : ContDiff ℝ ∞ (weight θ) := by
  apply ContDiff.deriv'
  simpa using step_smooth θ

lemma integral_weight {r : ℝ} (hr : 1 ≤ r) :
    ∫ t in Set.Ioo (1:ℝ) r, weight θ t = step θ r := by
  have h := step_smooth θ
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, weight,
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => h.differentiable (by simp) x)
      ((weight_smooth θ).continuous.intervalIntegrable _ _)]
  simp [step, θ.before 1 le_rfl]

/-- Resolve an arbitrary admissible transition into sharp steps. -/
theorem layer_cake (r : ℝ) :
    (∫ t in Set.Ioo (1:ℝ) 2, (Set.Iio r).indicator (weight θ) t) = step θ r := by
  rw [setIntegral_indicator measurableSet_Iio]
  have he : Set.Ioo (1:ℝ) 2 ∩ Set.Iio r = Set.Ioo 1 (min 2 r) := by
    ext t
    simp [lt_min_iff, and_assoc]
  rw [he]
  rcases le_total r 1 with hl|hl
  · rw [Set.Ioo_eq_empty_of_le ((min_le_right _ _).trans hl), setIntegral_empty,
      step, θ.before _ hl]
    simp
  rw [integral_weight θ (le_min one_le_two hl)]
  rcases le_total r 2 with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h, step, step, θ.after _ h, θ.after _ le_rfl]

variable {u : ℝ}

/-- Integrate the profile first in the center. Its nonsmooth maximum
norm is absorbed by the integral over a cube, already put on a fixed
domain in mass_eq. -/
theorem center_integral (Q : Window d) (f : ContDiffBump (0 : Space d)) (x : Space d)
    (t : ℝ) (hu : 0 < u) (ht : 2*u < t) :
    (∫ y, step θ ((t - rad Q (x-y)) / u) ∂shiftLaw f) =
      ∫ v in Set.Ioo (1:ℝ) 2, weight θ v * mass Q f (t-u*v,x) := by
  let μ := shiftLaw f
  let J := Set.Ioo (1:ℝ) 2
  let ρ := (volume : Measure ℝ).restrict J
  let R (y : Space d) := (t - rad Q (x-y))/u
  let B (y : Space d) (v : ℝ) := (Set.Iio (R y)).indicator (weight θ) v
  have hr : Continuous R := by
    have h := (rad_lip Q).continuous
    unfold R
    fun_prop
  have hB : Integrable (Function.uncurry B) (μ.prod ρ) := by
    have hi : Integrable (weight θ) ρ :=
      ((weight_smooth θ).continuous.integrableOn_Icc (a := 1) (b := 2)).mono_set Set.Ioo_subset_Icc_self
    have hm : MeasurableSet {p : Space d × ℝ | p.2 < R p.1} :=
      measurableSet_lt measurable_snd (hr.measurable.comp measurable_fst)
    exact (hi.comp_snd μ).indicator hm
  calc
    _ = ∫ y, ∫ v, B y v ∂ρ ∂μ :=
      integral_congr_ae (ae_of_all _ fun y => (layer_cake θ (R y)).symm)
    _ = ∫ v, ∫ y, B y v ∂μ ∂ρ := integral_integral_swap hB
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hv' : 0 < t - u*v := by nlinarith [hv.2]
      rw [← mass_eq Q f x hv', ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      have he : v ∈ Set.Iio (R y) ↔ y ∈ inside Q x (t-u*v) := by
        change v < (t - rad Q (x-y))/u ↔ rad Q (x-y) < t-u*v
        rw [lt_div_iff₀ hu]
        constructor <;> intro h <;> linarith
      unfold B
      by_cases h : v ∈ Set.Iio (R y)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (he.mp h), mul_one]
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (he.not.mp h), mul_zero]

end RoundDrop.Mollified
