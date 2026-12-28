-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- The optimizing dilatation for the pressure lower bound. -/
theorem kinetic_rescale {j m D κ v T : ℝ} (hj : 0 < j) (hm : 0 < m) (hd : 0 < D)
    (h : ∀ r : ℝ, 0 < r → κ * m ≤ r^2 * T + v / r^D) :
    (κ * j - v) * (m/j)^(1 + 2 / D) ≤ T := by
  let x : ℝ := m / j
  have hx : 0 < x := div_pos hm hj
  let r : ℝ := x ^ ((-1) / D)
  have hr : 0 < r := Real.rpow_pos_of_pos hx ((-1) / D)
  have hrD : r ^ D = x⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_mul hx.le]
    have hD : (-1) / D * D = -1 := div_mul_cancel₀ (-1 : ℝ) (ne_of_gt hd)
    rw [hD, Real.rpow_neg hx.le, Real.rpow_one]
  have hr2 : r ^ 2 = x ^ (-(2 / D)) := by
    rw [sq]
    dsimp only [r]
    rw [← Real.rpow_add hx]
    rw [show (-1) / D + (-1) / D = -(2 / D) by ring]
  have hv : v / x⁻¹ = v * x := by
    rw [div_eq_mul_inv, inv_inv]
  have h0 : κ * m ≤ x ^ (-(2 / D)) * T + v * x := by
    have hspec := h r hr
    rw [hr2, hrD, hv] at hspec
    exact hspec
  have hm_eq : m = x * j := (div_mul_cancel₀ m (ne_of_gt hj)).symm
  have h1 : (κ * j - v) * x ≤ x ^ (-(2 / D)) * T := by
    have h0' : κ * (x * j) ≤ x ^ (-(2 / D)) * T + v * x := by
      calc κ * (x * j) = κ * m := by rw [← hm_eq]
        _ ≤ x ^ (-(2 / D)) * T + v * x := h0
    have hsub : κ * (x * j) - v * x ≤ x ^ (-(2 / D)) * T :=
      sub_le_iff_le_add.mpr h0'
    calc (κ * j - v) * x = κ * (x * j) - v * x := by ring
      _ ≤ x ^ (-(2 / D)) * T := hsub
  have hxp : 0 < x ^ (2 / D) := Real.rpow_pos_of_pos hx (2 / D)
  have h2 : (κ * j - v) * x * x ^ (2 / D) ≤ x ^ (-(2 / D)) * T * x ^ (2 / D) :=
    mul_le_mul_of_nonneg_right h1 hxp.le
  have hlhs : (κ * j - v) * x ^ (1 + 2 / D) = (κ * j - v) * x * x ^ (2 / D) := by
    rw [Real.rpow_add hx, Real.rpow_one]
    ring
  have hrhs : x ^ (-(2 / D)) * T * x ^ (2 / D) = T := by
    have hinv : x ^ (-(2 / D)) * x ^ (2 / D) = 1 := by
      rw [Real.rpow_neg hx.le]
      exact inv_mul_cancel₀ (ne_of_gt hxp)
    calc x ^ (-(2 / D)) * T * x ^ (2 / D)
        = (x ^ (-(2 / D)) * x ^ (2 / D)) * T := by ring
      _ = 1 * T := by rw [hinv]
      _ = T := one_mul T
  calc (κ * j - v) * (m / j) ^ (1 + 2 / D)
      = (κ * j - v) * x ^ (1 + 2 / D) := rfl
    _ = (κ * j - v) * x * x ^ (2 / D) := hlhs
    _ ≤ x ^ (-(2 / D)) * T * x ^ (2 / D) := h2
    _ = T := hrhs

end RoundDrop
