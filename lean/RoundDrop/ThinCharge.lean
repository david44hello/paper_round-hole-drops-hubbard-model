-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- An error at the surface scale raised to a sublinear power
becomes negligible at that same scale. -/
theorem thin_charge (p C K : ℝ) (hp : 0 < p) (hp' : p < 1) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      ∀ x : ℝ, 0 ≤ x → x ≤ C*(j:ℝ)^p + 1 →
        K * (1 + x^p) ≤ ε * (j:ℝ)^p := by
  intro ε hε
  let M : ℝ := K * (1 + (C + 1) ^ p)
  have hp1 : 0 < 1 - p := sub_pos.mpr hp'
  have htend : Tendsto (fun j : ℕ => ((j : ℝ) ^ p) ^ (1 - p)) atTop atTop :=
    ((tendsto_rpow_atTop hp1).comp (tendsto_rpow_atTop hp)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), tendsto_atTop.mp htend (M * ε⁻¹)] with j hj hdiv
  intro x hx0 hx
  set S : ℝ := (j : ℝ) ^ p
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hS : 1 ≤ S := Real.one_le_rpow hj_real hp.le
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hSp : 1 ≤ S ^ p := Real.one_le_rpow hS hp.le
  have hSp_nonneg : 0 ≤ S ^ p := le_trans zero_le_one hSp
  have hC1 : 0 ≤ C + 1 := by linarith
  have hx_le : x ≤ (C + 1) * S := by
    calc x ≤ C * S + 1 := hx
      _ ≤ C * S + S := by linarith
      _ = (C + 1) * S := by ring
  have hxp : x ^ p ≤ (C + 1) ^ p * S ^ p := by
    calc x ^ p
        ≤ ((C + 1) * S) ^ p := Real.rpow_le_rpow hx0 hx_le hp.le
      _ = (C + 1) ^ p * S ^ p := by rw [Real.mul_rpow hC1 hS_pos.le]
  have h1 : 1 + x ^ p ≤ (1 + (C + 1) ^ p) * S ^ p := by
    calc 1 + x ^ p
        ≤ S ^ p + (C + 1) ^ p * S ^ p := add_le_add hSp hxp
      _ = (1 + (C + 1) ^ p) * S ^ p := by ring
  have hbound : M ≤ ε * S ^ (1 - p) := by
    calc M = M * (ε⁻¹ * ε) := by rw [inv_mul_cancel₀ (ne_of_gt hε), mul_one]
      _ = M * ε⁻¹ * ε := by ring
      _ ≤ S ^ (1 - p) * ε := mul_le_mul_of_nonneg_right hdiv hε.le
      _ = ε * S ^ (1 - p) := by ring
  have hS_split : S ^ (1 - p) * S ^ p = S := by
    rw [← Real.rpow_add hS_pos, sub_add_cancel, Real.rpow_one]
  calc K * (1 + x ^ p)
      ≤ K * ((1 + (C + 1) ^ p) * S ^ p) := mul_le_mul_of_nonneg_left h1 hK
    _ = M * S ^ p := by dsimp only [M]; ring
    _ ≤ (ε * S ^ (1 - p)) * S ^ p := mul_le_mul_of_nonneg_right hbound hSp_nonneg
    _ = ε * (S ^ (1 - p) * S ^ p) := by ring
    _ = ε * S := by rw [hS_split]

end RoundDrop
