-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Cancellation of the cost of the side walls by enlarging the array. -/
theorem wall_array_limit (d : ℕ) (hd : 2 ≤ d) (s cost c C : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (h : ∀ m : ℕ, 1 ≤ m →
      c * (2*s*m-2)^(d-1) ≤ 2*(m:ℝ)^(d-1)*cost + C*(m:ℝ)^(d-2)) :
    c/2 ≤ cost / (2*s)^(d-1) := by
  have h2 : Tendsto (fun m : ℕ => (2 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hbase_lim : Tendsto (fun m : ℕ => 2 * s - (2 : ℝ) / (m : ℝ)) atTop (𝓝 (2 * s)) := by
    have h0 : Tendsto (fun m : ℕ => 2 * s - (2 : ℝ) / (m : ℝ)) atTop (𝓝 (2 * s - 0)) :=
      tendsto_const_nhds.sub h2
    simpa using h0
  have hL : Tendsto (fun m : ℕ => c * (2 * s - (2 : ℝ) / (m : ℝ)) ^ (d - 1))
      atTop (𝓝 (c * (2 * s) ^ (d - 1))) :=
    tendsto_const_nhds.mul (hbase_lim.pow (d - 1))
  have hC : Tendsto (fun m : ℕ => C / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun m : ℕ => 2 * cost + C / (m : ℝ)) atTop (𝓝 (2 * cost)) := by
    have h0 : Tendsto (fun m : ℕ => 2 * cost + C / (m : ℝ)) atTop (𝓝 (2 * cost + 0)) :=
      tendsto_const_nhds.add hC
    simpa using h0
  have hev : ∀ᶠ m : ℕ in atTop,
      (0 : ℝ) ≤ (2 * cost + C / (m : ℝ)) - c * (2 * s - (2 : ℝ) / (m : ℝ)) ^ (d - 1) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ (d - 1) := pow_pos hm_pos (d - 1)
    have hd1 : d - 2 + 1 = d - 1 := by omega
    have hpow : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - 2) * (m : ℝ) := by
      rw [← pow_succ, hd1]
    have h1 : c * (2 * s * (m : ℝ) - 2) ^ (d - 1) ≤
        2 * (m : ℝ) ^ (d - 1) * cost + C * (m : ℝ) ^ (d - 2) := h m hm
    have h2' : c * (2 * s * (m : ℝ) - 2) ^ (d - 1) / (m : ℝ) ^ (d - 1) ≤
        (2 * (m : ℝ) ^ (d - 1) * cost + C * (m : ℝ) ^ (d - 2)) / (m : ℝ) ^ (d - 1) :=
      div_le_div_of_nonneg_right h1 hm_pow_pos.le
    have hlhs : c * (2 * s * (m : ℝ) - 2) ^ (d - 1) / (m : ℝ) ^ (d - 1) =
        c * (2 * s - (2 : ℝ) / (m : ℝ)) ^ (d - 1) := by
      rw [div_eq_iff hm_pow_pos.ne']
      have hbase : 2 * s * (m : ℝ) - 2 = (2 * s - (2 : ℝ) / (m : ℝ)) * (m : ℝ) := by
        calc
          2 * s * (m : ℝ) - 2 = 2 * s * (m : ℝ) - (2 : ℝ) / (m : ℝ) * (m : ℝ) := by
            rw [div_mul_cancel₀ (2 : ℝ) hm_ne]
          _ = (2 * s - (2 : ℝ) / (m : ℝ)) * (m : ℝ) := by ring
      rw [hbase, mul_pow]
      ring
    have hrhs : (2 * (m : ℝ) ^ (d - 1) * cost + C * (m : ℝ) ^ (d - 2)) / (m : ℝ) ^ (d - 1) =
        2 * cost + C / (m : ℝ) := by
      rw [div_eq_iff hm_pow_pos.ne']
      rw [hpow]
      calc
        2 * ((m : ℝ) ^ (d - 2) * (m : ℝ)) * cost + C * (m : ℝ) ^ (d - 2)
            = 2 * ((m : ℝ) ^ (d - 2) * (m : ℝ)) * cost +
                (C / (m : ℝ) * (m : ℝ)) * (m : ℝ) ^ (d - 2) := by
              rw [div_mul_cancel₀ C hm_ne]
        _ = (2 * cost + C / (m : ℝ)) * ((m : ℝ) ^ (d - 2) * (m : ℝ)) := by ring
    linarith
  have hdiff : 0 ≤ 2 * cost - c * (2 * s) ^ (d - 1) := ge_of_tendsto (hR.sub hL) hev
  have h2s_pos : (0 : ℝ) < 2 * s := by linarith
  have hpos : (0 : ℝ) < (2 * s) ^ (d - 1) := pow_pos h2s_pos (d - 1)
  have hden_pos : (0 : ℝ) < 2 * (2 * s) ^ (d - 1) := by positivity
  have hdiff_nonneg : 0 ≤ (2 * cost - c * (2 * s) ^ (d - 1)) / (2 * (2 * s) ^ (d - 1)) :=
    div_nonneg hdiff hden_pos.le
  have heq : (2 * cost - c * (2 * s) ^ (d - 1)) / (2 * (2 * s) ^ (d - 1)) =
      cost / (2 * s) ^ (d - 1) - c / 2 := by
    rw [div_eq_iff hden_pos.ne']
    calc
      2 * cost - c * (2 * s) ^ (d - 1)
          = 2 * (cost / (2 * s) ^ (d - 1) * (2 * s) ^ (d - 1)) - c * (2 * s) ^ (d - 1) := by
            rw [div_mul_cancel₀ cost hpos.ne']
      _ = (cost / (2 * s) ^ (d - 1) - c / 2) * (2 * (2 * s) ^ (d - 1)) := by ring
  linarith

theorem bulk_array_limit (d : ℕ) (hd : 1 ≤ d) (cost C : ℝ)
    (h : ∀ m : ℕ, 1 ≤ m → 0 ≤ (m:ℝ)^d * cost + C*(m:ℝ)^(d-1)) :
    0 ≤ cost := by
  have hC : Tendsto (fun m : ℕ => C / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun m : ℕ => cost + C / (m : ℝ)) atTop (𝓝 cost) := by
    have h0 : Tendsto (fun m : ℕ => cost + C / (m : ℝ)) atTop (𝓝 (cost + 0)) :=
      tendsto_const_nhds.add hC
    simpa using h0
  have hev : ∀ᶠ m : ℕ in atTop, (0 : ℝ) ≤ cost + C / (m : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
    have hpow : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have h1 : 0 ≤ (m : ℝ) ^ d * cost + C * (m : ℝ) ^ (d - 1) := h m hm
    have h2 : 0 ≤ ((m : ℝ) ^ d * cost + C * (m : ℝ) ^ (d - 1)) / (m : ℝ) ^ d :=
      div_nonneg h1 hm_pow_pos.le
    have h3 : ((m : ℝ) ^ d * cost + C * (m : ℝ) ^ (d - 1)) / (m : ℝ) ^ d =
        cost + C / (m : ℝ) := by
      rw [div_eq_iff hm_pow_pos.ne']
      rw [hpow]
      calc
        (m : ℝ) ^ (d - 1) * (m : ℝ) * cost + C * (m : ℝ) ^ (d - 1)
            = (m : ℝ) ^ (d - 1) * (m : ℝ) * cost +
                (C / (m : ℝ) * (m : ℝ)) * (m : ℝ) ^ (d - 1) := by
              rw [div_mul_cancel₀ C hm_ne]
        _ = (cost + C / (m : ℝ)) * ((m : ℝ) ^ (d - 1) * (m : ℝ)) := by ring
    linarith
  exact ge_of_tendsto hlim hev

end RoundDrop
