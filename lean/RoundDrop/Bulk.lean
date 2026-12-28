-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Geometry

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

/-- The two non-sharp surface bounds from the earlier connected-region paper. -/
def SurfaceOrder (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    kappaConst d * n ≤ energyAt d n ∧
    energyAt d n ≤ kappaConst d * n + C * surfaceScale d n

theorem stretch_power (d : Dim) (n : ℕ) :
    stretch d n ^ (d.toNat - 1) = surfaceScale d n := by
  rw [stretch, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  unfold surfaceScale power
  congr 1
  cases d <;> norm_num [Dim.toReal, Dim.toNat]

theorem surface_large (d : Dim) : Tendsto (surfaceScale d) atTop atTop :=
  (tendsto_rpow_atTop (power_pos d)).comp tendsto_natCast_atTop_atTop

theorem surface_small (d : Dim) :
    Tendsto (fun j : ℕ => surfaceScale d j / j) atTop (𝓝 0) := by
  have hr := (tendsto_rpow_atTop (sub_pos.mpr (power_lt d))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (tendsto_inv_atTop_zero.comp hr).congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  change ((j:ℝ) ^ (1-power d))⁻¹ = _
  rw [Real.rpow_sub hp, Real.rpow_one, inv_div]
  rfl

theorem bulk_limit (h : SurfaceOrder d) :
    Tendsto (fun n : ℕ => energyAt d n / n) atTop (𝓝 (kappaConst d)) := by
  obtain ⟨C,_,h⟩ := h
  have htop : Tendsto (fun n : ℕ => kappaConst d + C * (surfaceScale d n / n))
      atTop (𝓝 (kappaConst d)) := by
    simpa using (surface_small d).const_mul C |>.const_add (kappaConst d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr (h n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hu := div_le_div_of_nonneg_right (h n hn).2 hp.le
    rwa [add_div, mul_div_cancel_right₀ _ hp.ne', mul_div_assoc] at hu

end RoundDrop
