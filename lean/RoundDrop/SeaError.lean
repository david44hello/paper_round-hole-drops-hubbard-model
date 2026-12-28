-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.AllModes

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open OptimalBalls (qWeight_nonneg)
open RoundDrop.Compact
namespace LocalizationProof
variable {d : Dim} {u : Orbitals d} {f : Space d → ℝ}

lemma cost_nonneg (f : Space d → ℝ) : 0 ≤ cost f :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (qWeight_nonneg _)

lemma sea_raw (hf : SmoothTest f) (h : u.IsState) :
    |seaError u f| ≤ 1 / 2 * volume.real u.occupied *
      ∫ q, ‖four f q‖ * ∫ ξ, diff low q ξ := by
  have hΩ := measurableSet_toMeasurable volume u.occupied
  have hh := OptimalBalls.sea_term hf hΩ
    (by rw [measure_toMeasurable]; exact h.measure) (by cases d <;> decide) (kappaConst d)
  rw [pressure_value,measureReal_def,measure_toMeasurable,
    Measure.restrict_congr_set h.occ.toMeasurable_ae_eq] at hh
  exact hh

theorem sea_bound (d : Dim) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : Space d → ℝ, SmoothTest f → ∀ u : Orbitals d, u.IsState →
      |seaError u f| ≤ B * budget u * cost f := by
  obtain ⟨C,hC,h⟩ := Temperature.rescale_low (d := d.toNat) (by cases d <;> decide)
    (HubbardSurface.Sec1.kappaConst_pos d)
  refine ⟨C/2,half_pos hC,fun f hf u hu => (sea_raw hf hu).trans ?_⟩
  have he : (∫ q, ‖four f q‖ * ∫ ξ, diff low q ξ) ≤ C * cost f := by
    unfold cost
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun q =>
      mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      ((weight_int hf).const_mul _) ?_
    filter_upwards with q
    change ‖four f q‖ * _ ≤ C * (‖four f q‖ * weight q)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h q).2 (norm_nonneg _)
  calc
    _ ≤ 1/2 * volume.real u.occupied * (C * cost f) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = C/2 * volume.real u.occupied * cost f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (budget_volume hu) (half_pos hC).le) (cost_nonneg f)

theorem error_bound (d : Dim) : ErrorBound d := by
  obtain ⟨B,hB,hs⟩ := sea_bound d
  obtain ⟨D,hD,ha⟩ := all_modes d
  refine ⟨D+B,add_pos hD hB,fun f hc ht u hu => ?_⟩
  have hf := smooth_test hc ht
  rw [← abs_neg, form_decomposition hf hu,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha f hf u hu) (hs f hf u hu))

end LocalizationProof

theorem localization_fixed (d : Dim) : Compact.FixedTest d :=
  LocalizationProof.fixed (LocalizationProof.error_bound d)

theorem lemma_5_1 (d : Dim) : Localization d :=
  LocalizationProof.localization (LocalizationProof.error_bound d)

end RoundDrop
