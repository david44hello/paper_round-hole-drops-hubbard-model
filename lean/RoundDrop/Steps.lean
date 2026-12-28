-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Squeezing finite increments between occupied and unoccupied levels.
The index starts at zero. A is the set of all spectra at a given size. -/
theorem fixed_increment (E : ℕ → ℝ) (κ : ℝ) (A : ℕ → Set (ℕ → ℝ))
    (hne : ∀ n : ℕ, 1 ≤ n → (A n).Nonempty)
    (hmono : ∀ n : ℕ, 1 ≤ n → ∀ a ∈ A n, Monotone a)
    (hvar : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∀ a ∈ A n,
      E m ≤ E n + (∑ i ∈ Finset.range m, a i) - ∑ i ∈ Finset.range n, a i)
    (hlev : ∀ z : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ a ∈ A n,
      |a (((n : ℤ) + z).toNat) - κ| ≤ ε) :
    ∀ k : ℕ, 1 ≤ k → Tendsto (fun j : ℕ => E (j+k) - E j) atTop (𝓝 (κ * k)) := by
  intro k hk
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := le_of_lt hk_pos
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have h2k_ne : (2 : ℝ) * (k : ℝ) ≠ 0 := ne_of_gt h2k_pos
  let δ : ℝ := ε / (2 * (k : ℝ))
  have hδ : 0 < δ := div_pos hε h2k_pos
  have hkd : (k : ℝ) * δ = ε / 2 := by
    have h1 : δ * (2 * (k : ℝ)) = ε := div_mul_cancel₀ ε h2k_ne
    have h2 : δ * (2 * (k : ℝ)) = 2 * ((k : ℝ) * δ) := by ring
    linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlev (k : ℤ) δ hδ)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlev (-(k : ℤ)) δ hδ)
  refine ⟨N₁ + N₂ + 1, fun j hj => ?_⟩
  obtain ⟨a, ha⟩ := hne j (by omega)
  have hvar_ub := hvar j (j + k) (by omega) (by omega) a ha
  rw [Finset.sum_range_add] at hvar_ub
  have hsum_ub : ∑ i ∈ Finset.range k, a (j + i) ≤ (k : ℝ) * a (j + k) := by
    calc ∑ i ∈ Finset.range k, a (j + i)
        ≤ ∑ _i ∈ Finset.range k, a (j + k) := by
          refine Finset.sum_le_sum fun i hi => hmono j (by omega) a ha ?_
          have hi' : i < k := Finset.mem_range.mp hi
          omega
      _ = (k : ℝ) * a (j + k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ha_close : |a (j + k) - κ| ≤ δ := by
    have h := hN₁ j (by omega) a ha
    have htoNat : ∀ m : ℕ, ((m : ℤ)).toNat = m := fun m => by simp
    have hidx : ((j : ℤ) + (k : ℤ)).toNat = j + k := by
      calc ((j : ℤ) + (k : ℤ)).toNat
          = (((j + k : ℕ) : ℤ)).toNat := by rw [Nat.cast_add]
        _ = j + k := htoNat (j + k)
    rwa [hidx] at h
  have ha_ub : a (j + k) ≤ κ + δ := by
    linarith [(abs_le.mp ha_close).2]
  have hka_ub : (k : ℝ) * a (j + k) ≤ (k : ℝ) * (κ + δ) :=
    mul_le_mul_of_nonneg_left ha_ub hk_nonneg
  have h_ub : E (j + k) - E j ≤ κ * (k : ℝ) + ε / 2 := by
    have hexp : (k : ℝ) * (κ + δ) = κ * (k : ℝ) + (k : ℝ) * δ := by ring
    linarith
  obtain ⟨b, hb⟩ := hne (j + k) (by omega)
  have hvar_lb := hvar (j + k) j (by omega) (by omega) b hb
  rw [Finset.sum_range_add] at hvar_lb
  have hsum_lb : (k : ℝ) * b j ≤ ∑ i ∈ Finset.range k, b (j + i) := by
    calc (k : ℝ) * b j
        = ∑ _i ∈ Finset.range k, b j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range k, b (j + i) := by
          refine Finset.sum_le_sum fun i _ => hmono (j + k) (by omega) b hb ?_
          omega
  have hb_close : |b j - κ| ≤ δ := by
    have h := hN₂ (j + k) (by omega) b hb
    have hidx : (((j + k : ℕ) : ℤ) + -(k : ℤ)).toNat = j := by
      calc (((j + k : ℕ) : ℤ) + -(k : ℤ)).toNat
          = ((j : ℤ)).toNat := by
            congr 1
            rw [Nat.cast_add]
            ring
        _ = j := by simp
    rwa [hidx] at h
  have hb_lb : κ - δ ≤ b j := by
    linarith [(abs_le.mp hb_close).1]
  have hkb_lb : (k : ℝ) * (κ - δ) ≤ (k : ℝ) * b j :=
    mul_le_mul_of_nonneg_left hb_lb hk_nonneg
  have h_lb : κ * (k : ℝ) - ε / 2 ≤ E (j + k) - E j := by
    have hexp : (k : ℝ) * (κ - δ) = κ * (k : ℝ) - (k : ℝ) * δ := by ring
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end RoundDrop
