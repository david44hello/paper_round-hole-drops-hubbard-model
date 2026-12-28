-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

private lemma tangent_gap_two (x : ℝ) :
    1 + 2 * (x - 1) + (1 / 100 : ℝ) * |x - 1| * min 1 |x - 1| ≤ x ^ 2 := by
  have h1 : |x - 1| * min (1 : ℝ) |x - 1| ≤ |x - 1| * |x - 1| :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
  have h2 : (0 : ℝ) ≤ |x - 1| * |x - 1| := mul_self_nonneg _
  have h3 : (1 / 100 : ℝ) * |x - 1| * min (1 : ℝ) |x - 1| ≤ (x - 1) ^ 2 := by
    calc (1 / 100 : ℝ) * |x - 1| * min (1 : ℝ) |x - 1|
        = (1 / 100 : ℝ) * (|x - 1| * min (1 : ℝ) |x - 1|) := by ring
      _ ≤ |x - 1| * |x - 1| := by linarith
      _ = |x - 1| ^ 2 := (sq _).symm
      _ = (x - 1) ^ 2 := sq_abs _
  have h4 : x ^ 2 - (1 + 2 * (x - 1)) = (x - 1) ^ 2 := by ring
  linarith

private lemma tangent_gap_three (t : ℝ) (ht : 0 ≤ t) :
    1 + (5 / 3 : ℝ) * (t ^ 3 - 1) + (1 / 100 : ℝ) * |t ^ 3 - 1| * min 1 |t ^ 3 - 1| ≤
      t ^ 5 := by
  rcases le_total t 2 with ht2 | ht2
  · have hpoly_nn : (0 : ℝ) ≤ t ^ 2 + t + 1 := by nlinarith [sq_nonneg t]
    have hpoly_le : t ^ 2 + t + 1 ≤ 7 := by nlinarith
    have habs : |t ^ 3 - 1| ≤ 7 * |t - 1| := by
      have hfac : t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hpoly_nn]
      calc |t - 1| * (t ^ 2 + t + 1)
          ≤ |t - 1| * 7 := mul_le_mul_of_nonneg_left hpoly_le (abs_nonneg _)
        _ = 7 * |t - 1| := mul_comm _ _
    have hprod : |t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1| ≤ 49 * (t - 1) ^ 2 := by
      calc |t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1|
          ≤ |t ^ 3 - 1| * |t ^ 3 - 1| :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
        _ ≤ (7 * |t - 1|) * (7 * |t - 1|) :=
            mul_le_mul habs habs (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
        _ = 49 * |t - 1| ^ 2 := by ring
        _ = 49 * (t - 1) ^ 2 := by rw [sq_abs]
    have hcubic : (2 : ℝ) ≤ 3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2 := by
      have ht3_nn : (0 : ℝ) ≤ t ^ 3 := pow_nonneg ht 3
      have ht2_nn : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
      linarith
    have hlower : 2 * (t - 1) ^ 2 ≤ 3 * t ^ 5 - 5 * t ^ 3 + 2 := by
      calc 2 * (t - 1) ^ 2
          = (t - 1) ^ 2 * 2 := by ring
        _ ≤ (t - 1) ^ 2 * (3 * t ^ 3 + 6 * t ^ 2 + 4 * t + 2) :=
            mul_le_mul_of_nonneg_left hcubic (sq_nonneg _)
        _ = 3 * t ^ 5 - 5 * t ^ 3 + 2 := by ring
    have hprod' : (1 / 100 : ℝ) * |t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1| ≤
        (49 / 100 : ℝ) * (t - 1) ^ 2 := by
      have hassoc : (1 / 100 : ℝ) * |t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1| =
          (1 / 100 : ℝ) * (|t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1|) := by ring
      rw [hassoc]
      linarith
    have hsq : (0 : ℝ) ≤ (t - 1) ^ 2 := sq_nonneg _
    linarith
  · have ht2_sq : (4 : ℝ) ≤ t ^ 2 := by nlinarith
    have ht3_ge : (1 : ℝ) ≤ t ^ 3 := by
      have h1 : (2 : ℝ) * 4 ≤ t * t ^ 2 :=
        mul_le_mul ht2 ht2_sq (by norm_num) ht
      have h2 : t * t ^ 2 = t ^ 3 := by ring
      linarith
    have ht3_sub : (0 : ℝ) ≤ t ^ 3 - 1 := by linarith
    have ht3_nn : (0 : ℝ) ≤ t ^ 3 := by linarith
    have hprod : |t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1| ≤ t ^ 3 := by
      calc |t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1|
          ≤ |t ^ 3 - 1| * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
        _ = t ^ 3 - 1 := by rw [mul_one, abs_of_nonneg ht3_sub]
        _ ≤ t ^ 3 := by linarith
    have ht5_ge : 4 * t ^ 3 ≤ t ^ 5 := by
      have h1 : (4 : ℝ) * t ^ 3 ≤ t ^ 2 * t ^ 3 :=
        mul_le_mul_of_nonneg_right ht2_sq ht3_nn
      have h2 : t ^ 2 * t ^ 3 = t ^ 5 := by ring
      linarith
    have hprod' : (1 / 100 : ℝ) * |t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1| ≤
        (1 / 100 : ℝ) * t ^ 3 := by
      have hassoc : (1 / 100 : ℝ) * |t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1| =
          (1 / 100 : ℝ) * (|t ^ 3 - 1| * min (1 : ℝ) |t ^ 3 - 1|) := by ring
      rw [hassoc]
      linarith
    linarith

/-- Quantitative strict convexity in the two possible spatial dimensions. -/
theorem tangent_gap (d : ℕ) (hd : d = 2 ∨ d = 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
      1 + (1 + 2/(d:ℝ)) * (x-1) + c * |x-1| * min 1 |x-1| ≤
        x ^ (1 + 2/(d:ℝ)) := by
  refine ⟨1 / 100, by norm_num, fun x hx => ?_⟩
  rcases hd with rfl | rfl
  · have hcoeff : (1 : ℝ) + 2 / ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcoeff]
    have hpow : x ^ (2 : ℝ) = x ^ 2 := by
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_natCast]
    rw [hpow]
    exact tangent_gap_two x
  · have hcoeff : (1 : ℝ) + 2 / ((3 : ℕ) : ℝ) = 5 / 3 := by norm_num
    rw [hcoeff]
    let t : ℝ := x ^ ((1 : ℝ) / 3)
    have ht_def : t = x ^ ((1 : ℝ) / 3) := rfl
    have ht0 : 0 ≤ t := Real.rpow_nonneg hx _
    have ht3 : t ^ 3 = x := by
      rw [← Real.rpow_natCast, ht_def, ← Real.rpow_mul hx]
      have h1 : (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 := by norm_num
      rw [h1, Real.rpow_one]
    have ht5 : x ^ (5 / 3 : ℝ) = t ^ 5 := by
      rw [← Real.rpow_natCast, ht_def, ← Real.rpow_mul hx]
      have h5 : (1 : ℝ) / 3 * ((5 : ℕ) : ℝ) = 5 / 3 := by norm_num
      rw [h5]
    rw [ht5, ← ht3]
    exact tangent_gap_three t ht0

end RoundDrop
