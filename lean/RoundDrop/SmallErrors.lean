-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

private lemma exists_small_scale {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ 12 * s ^ 2 + 6 * s ≤ η * ε / 2 := by
  let s : ℝ := min 1 (η * ε / 36)
  have hs_pos : 0 < s := lt_min zero_lt_one (div_pos (mul_pos hη hε) (by norm_num))
  have hs_le_one : s ≤ 1 := min_le_left _ _
  have hs_le : s ≤ η * ε / 36 := min_le_right _ _
  have hs_sq : s ^ 2 ≤ s := by
    calc s ^ 2 = s * s := sq s
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right hs_le_one hs_pos.le
      _ = s := one_mul s
  exact ⟨s, hs_pos, by linarith⟩

private lemma ceil_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Nat.ceil x ∧ x ≤ (Nat.ceil x : ℝ) ∧
      (Nat.ceil x : ℝ) ≤ 2 * x ∧ (Nat.ceil x : ℝ) + 1 ≤ 3 * x := by
  have hle : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have h1r : (1 : ℝ) ≤ (Nat.ceil x : ℝ) := le_trans hx hle
  have h1 : 1 ≤ Nat.ceil x := by exact_mod_cast h1r
  exact ⟨h1, hle, by linarith, by linarith⟩

/-- Loss of a bounded number of levels in a small spectral window
does not spoil simultaneous number estimates on a fixed finite family. -/
theorem number_error (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop, ∃ k : ℕ, 1 ≤ k ∧
      ∀ n : ℝ, 0 ≤ n → n ≤ δ * j →
        Real.sqrt (n / k) +
          (2 * k + 2 * Real.sqrt ((j:ℝ) * (k+1))) / (η * j) ≤ ε := by
  obtain ⟨s, hs_pos, hpoly⟩ := exists_small_scale hη hε
  let u : ℝ := 3 * s ^ 2
  have hu_pos : 0 < u := mul_pos (by norm_num) (pow_pos hs_pos 2)
  have hε2_pos : 0 < ε / 2 := div_pos hε (by norm_num)
  refine ⟨u * (ε / 2) ^ 2, mul_pos hu_pos (pow_pos hε2_pos 2), ?_⟩
  rw [eventually_atTop]
  refine ⟨Nat.ceil (1 / u), ?_⟩
  intro j hj
  have h1u : 1 / u ≤ (j : ℝ) :=
    le_trans (Nat.le_ceil (1 / u)) (Nat.cast_le.mpr hj)
  have hj_pos : (0 : ℝ) < (j : ℝ) :=
    lt_of_lt_of_le (div_pos zero_lt_one hu_pos) h1u
  have huj : 1 ≤ u * (j : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hu_pos).1 h1u
  let k : ℕ := Nat.ceil (u * (j : ℝ))
  have ⟨hk_ge1, huk, hk_le, hk1_le⟩ :
      1 ≤ k ∧ u * (j : ℝ) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ 2 * (u * (j : ℝ)) ∧ (k : ℝ) + 1 ≤ 3 * (u * (j : ℝ)) :=
    ceil_bounds huj
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  refine ⟨k, hk_ge1, ?_⟩
  intro n _hn0 hn_le
  have hnk : n ≤ (ε / 2) ^ 2 * (k : ℝ) := by
    calc n ≤ u * (ε / 2) ^ 2 * (j : ℝ) := hn_le
      _ = (ε / 2) ^ 2 * (u * (j : ℝ)) := by ring
      _ ≤ (ε / 2) ^ 2 * (k : ℝ) :=
        mul_le_mul_of_nonneg_left huk (pow_pos hε2_pos 2).le
  have hterm1 : Real.sqrt (n / (k : ℝ)) ≤ ε / 2 := by
    calc Real.sqrt (n / (k : ℝ))
        ≤ Real.sqrt ((ε / 2) ^ 2) :=
          Real.sqrt_le_sqrt ((div_le_iff₀ hk_pos).2 hnk)
      _ = ε / 2 := Real.sqrt_sq hε2_pos.le
  have hprod : (j : ℝ) * ((k : ℝ) + 1) ≤ (3 * s * (j : ℝ)) ^ 2 := by
    calc (j : ℝ) * ((k : ℝ) + 1)
        ≤ (j : ℝ) * (3 * (u * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hk1_le hj_pos.le
      _ = (3 * s * (j : ℝ)) ^ 2 := by
        dsimp only [u]
        ring
  have hsqrt2 : Real.sqrt ((j : ℝ) * ((k : ℝ) + 1)) ≤ 3 * s * (j : ℝ) := by
    calc Real.sqrt ((j : ℝ) * ((k : ℝ) + 1))
        ≤ Real.sqrt ((3 * s * (j : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 3 * s * (j : ℝ) :=
        Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hs_pos.le) hj_pos.le)
  have hnum : 2 * (k : ℝ) + 2 * Real.sqrt ((j : ℝ) * ((k : ℝ) + 1)) ≤
      (ε / 2) * (η * (j : ℝ)) := by
    calc 2 * (k : ℝ) + 2 * Real.sqrt ((j : ℝ) * ((k : ℝ) + 1))
        ≤ 2 * (2 * (u * (j : ℝ))) + 2 * (3 * s * (j : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hk_le (by norm_num))
            (mul_le_mul_of_nonneg_left hsqrt2 (by norm_num))
      _ = (12 * s ^ 2 + 6 * s) * (j : ℝ) := by
        dsimp only [u]
        ring
      _ ≤ (η * ε / 2) * (j : ℝ) := mul_le_mul_of_nonneg_right hpoly hj_pos.le
      _ = (ε / 2) * (η * (j : ℝ)) := by ring
  have hterm2 :
      (2 * (k : ℝ) + 2 * Real.sqrt ((j : ℝ) * ((k : ℝ) + 1))) / (η * (j : ℝ)) ≤ ε / 2 :=
    (div_le_iff₀ (mul_pos hη hj_pos)).2 hnum
  calc Real.sqrt (n / k) + (2 * k + 2 * Real.sqrt ((j : ℝ) * (k + 1))) / (η * j)
      ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := by ring

end RoundDrop
