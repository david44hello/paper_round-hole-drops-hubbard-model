-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- A uniform modulus for the short flat part of a convex sum.
q is the reciprocal of the power, t is e_j/j, z is the top level. -/
theorem gap_modulus (κ q c δ : ℝ) (hk : 0 < κ) (hq : 0 < q) (hq' : q ≤ 1)
    (hc : 0 < c) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y t z : ℝ, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 4 →
      1 + q⁻¹ * (x-1) + c * |x-1| * min 1 |x-1| ≤ y →
      |t-κ| ≤ η → |z-κ| ≤ η →
      (κ - (1-q)*t) * y ≤ q*t + (x-1)*z →
      |x-1| < δ := by
  have hmin : 0 < min 1 δ := lt_min zero_lt_one hd
  let η : ℝ := q * κ * c * δ * min 1 δ / 10
  have hη : 0 < η :=
    div_pos (mul_pos (mul_pos (mul_pos (mul_pos hq hk) hc) hd) hmin) (by norm_num : (0 : ℝ) < 10)
  refine ⟨η, hη, ?_⟩
  intro x y t z hx0 hx2 hy0 hy4 htan ht hz hbound
  by_contra hlt
  have hge : δ ≤ |x - 1| := not_lt.mp hlt
  have hmin_le : min 1 δ ≤ min 1 |x - 1| :=
    le_min (min_le_left 1 δ) ((min_le_right 1 δ).trans hge)
  have hprod : δ * min 1 δ ≤ |x - 1| * min 1 |x - 1| :=
    mul_le_mul hge hmin_le (le_of_lt hmin) (abs_nonneg (x - 1))
  have hc_le : c * δ * min 1 δ ≤ c * |x - 1| * min 1 |x - 1| := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (le_of_lt hc)
  have hqk_pos : 0 < q * κ := mul_pos hq hk
  have hlow1 : q * κ * (1 + q⁻¹ * (x - 1) + c * |x - 1| * min 1 |x - 1|) ≤ q * κ * y :=
    mul_le_mul_of_nonneg_left htan (le_of_lt hqk_pos)
  have hqinv : q * κ * (q⁻¹ * (x - 1)) = κ * (x - 1) := by
    calc q * κ * (q⁻¹ * (x - 1))
        = (q * q⁻¹) * (κ * (x - 1)) := by ring
      _ = 1 * (κ * (x - 1)) := by rw [mul_inv_cancel₀ (ne_of_gt hq)]
      _ = κ * (x - 1) := by ring
  have hlow_eq :
      q * κ * (1 + q⁻¹ * (x - 1) + c * |x - 1| * min 1 |x - 1|) =
      q * κ + κ * (x - 1) + q * κ * (c * |x - 1| * min 1 |x - 1|) := by
    calc q * κ * (1 + q⁻¹ * (x - 1) + c * |x - 1| * min 1 |x - 1|)
        = q * κ + q * κ * (q⁻¹ * (x - 1)) + q * κ * (c * |x - 1| * min 1 |x - 1|) := by ring
      _ = q * κ + κ * (x - 1) + q * κ * (c * |x - 1| * min 1 |x - 1|) := by rw [hqinv]
  have h10η_le : 10 * η ≤ q * κ * (c * |x - 1| * min 1 |x - 1|) := by
    have h1 : q * κ * (c * δ * min 1 δ) ≤ q * κ * (c * |x - 1| * min 1 |x - 1|) :=
      mul_le_mul_of_nonneg_left hc_le (le_of_lt hqk_pos)
    have h2 : 10 * η = q * κ * (c * δ * min 1 δ) := by
      dsimp only [η]
      ring
    linarith
  have hlow : q * κ + κ * (x - 1) + 10 * η ≤ q * κ * y := by
    linarith
  have hup_id :
      q * κ * y - (q * κ + κ * (x - 1) + q * (t - κ) + (1 - q) * (t - κ) * y + (x - 1) * (z - κ)) =
      (κ - (1 - q) * t) * y - (q * t + (x - 1) * z) := by
    ring
  have hup :
      q * κ * y ≤ q * κ + κ * (x - 1) + q * (t - κ) + (1 - q) * (t - κ) * y + (x - 1) * (z - κ) := by
    linarith
  have ht_le : t - κ ≤ η := (le_abs_self (t - κ)).trans ht
  have herr1 : q * (t - κ) ≤ η := by
    calc q * (t - κ)
        ≤ q * η := mul_le_mul_of_nonneg_left ht_le (le_of_lt hq)
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right hq' (le_of_lt hη)
      _ = η := one_mul η
  have h1q_nonneg : 0 ≤ 1 - q := by linarith
  have h1q_le : 1 - q ≤ 1 := by linarith
  have h1qy_nonneg : 0 ≤ (1 - q) * y := mul_nonneg h1q_nonneg hy0
  have h1qy_le : (1 - q) * y ≤ 4 := by
    calc (1 - q) * y
        ≤ 1 * 4 := mul_le_mul h1q_le hy4 hy0 zero_le_one
      _ = 4 := by norm_num
  have herr2 : (1 - q) * (t - κ) * y ≤ 4 * η := by
    calc (1 - q) * (t - κ) * y
        = (1 - q) * y * (t - κ) := by ring
      _ ≤ (1 - q) * y * η := mul_le_mul_of_nonneg_left ht_le h1qy_nonneg
      _ ≤ 4 * η := mul_le_mul_of_nonneg_right h1qy_le (le_of_lt hη)
  have hx_abs : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have herr3 : (x - 1) * (z - κ) ≤ η := by
    calc (x - 1) * (z - κ)
        ≤ |(x - 1) * (z - κ)| := le_abs_self _
      _ = |x - 1| * |z - κ| := abs_mul (x - 1) (z - κ)
      _ ≤ 1 * η := mul_le_mul hx_abs hz (abs_nonneg (z - κ)) zero_le_one
      _ = η := one_mul η
  linarith

end RoundDrop
