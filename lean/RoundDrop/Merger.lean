-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Uniformity when both contributions have comparable size. -/
theorem merger_uniform (E : ℕ → ℝ) (κ b p : ℝ) (hp : 0 < p)
    (h : Tendsto (fun j : ℕ => (E j - κ * j) / (j : ℝ)^p) atTop (𝓝 b)) :
    ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      ∀ k : ℕ, ζ * j ≤ (k : ℝ) → k ≤ j →
        |E j + E k - E (j+k) - b * ((j : ℝ)^p + (k : ℝ)^p - ((j+k : ℕ) : ℝ)^p)| ≤
          ε * (j : ℝ)^p := by
  intro ζ hζ0 _ ε hε
  have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p
  have hdenom : 0 < 2 + (2 : ℝ) ^ p := by linarith
  set δ : ℝ := ε / (2 + (2 : ℝ) ^ p)
  have hδ : 0 < δ := div_pos hε hdenom
  have hδε : δ * (2 + (2 : ℝ) ^ p) = ε := div_mul_cancel₀ ε (ne_of_gt hdenom)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h δ hδ
  set M : ℕ := max N 1
  have hbound : ∀ n : ℕ, M ≤ n →
      |E n - κ * (n : ℝ) - b * (n : ℝ) ^ p| ≤ δ * (n : ℝ) ^ p := by
    intro n hnM
    have hnN : N ≤ n := le_trans (le_max_left N 1) hnM
    have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hnM)
    have hdist : |(E n - κ * (n : ℝ)) / (n : ℝ) ^ p - b| < δ := by
      have h' := hN n hnN
      rwa [Real.dist_eq] at h'
    have hr : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) p
    have hlhs : E n - κ * (n : ℝ) - b * (n : ℝ) ^ p =
        ((E n - κ * (n : ℝ)) / (n : ℝ) ^ p - b) * (n : ℝ) ^ p := by
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hr)]
    rw [hlhs, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right hdist.le hr.le
  have htri : ∀ x y z : ℝ, |x + y - z| ≤ |x| + |y| + |z| := by
    intro x y z
    have h1 : |x + y + (-z)| ≤ |x + y| + |-z| := abs_add_le (x + y) (-z)
    have h2 : |x + y| ≤ |x| + |y| := abs_add_le x y
    rw [← sub_eq_add_neg, abs_neg] at h1
    linarith
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge ((M : ℝ) / ζ)
  refine Filter.eventually_atTop.2 ⟨max M J₀, fun j hj k hζk hkj => ?_⟩
  have hjM : M ≤ j := le_trans (le_max_left M J₀) hj
  have hjJ₀ : J₀ ≤ j := le_trans (le_max_right M J₀) hj
  have hM_le_ζj : (M : ℝ) ≤ ζ * (j : ℝ) := by
    have h1 : (M : ℝ) / ζ ≤ (j : ℝ) := le_trans hJ₀ (Nat.cast_le.mpr hjJ₀)
    have h2 : (M : ℝ) / ζ * ζ ≤ (j : ℝ) * ζ := mul_le_mul_of_nonneg_right h1 hζ0.le
    rw [div_mul_cancel₀ _ (ne_of_gt hζ0), mul_comm] at h2
    exact h2
  have hkM : M ≤ k := Nat.cast_le.mp (le_trans hM_le_ζj hζk)
  have hjkM : M ≤ j + k := le_trans hjM (Nat.le_add_right j k)
  have hEj := hbound j hjM
  have hEk := hbound k hkM
  have hEjk := hbound (j + k) hjkM
  have hkp : (k : ℝ) ^ p ≤ (j : ℝ) ^ p :=
    Real.rpow_le_rpow (Nat.cast_nonneg k) (Nat.cast_le.mpr hkj) hp.le
  have hjk_le : ((j + k : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
    rw [Nat.cast_add]
    have hkj' : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
    linarith
  have hjkp : ((j + k : ℕ) : ℝ) ^ p ≤ (2 : ℝ) ^ p * (j : ℝ) ^ p := by
    calc ((j + k : ℕ) : ℝ) ^ p
        ≤ (2 * (j : ℝ)) ^ p := Real.rpow_le_rpow (Nat.cast_nonneg (j + k)) hjk_le hp.le
      _ = (2 : ℝ) ^ p * (j : ℝ) ^ p :=
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg j)
  have hsplit :
      E j + E k - E (j + k) - b * ((j : ℝ) ^ p + (k : ℝ) ^ p - ((j + k : ℕ) : ℝ) ^ p) =
        (E j - κ * (j : ℝ) - b * (j : ℝ) ^ p) +
        (E k - κ * (k : ℝ) - b * (k : ℝ) ^ p) -
        (E (j + k) - κ * ((j + k : ℕ) : ℝ) - b * ((j + k : ℕ) : ℝ) ^ p) := by
    rw [Nat.cast_add]
    ring
  calc |E j + E k - E (j + k) - b * ((j : ℝ) ^ p + (k : ℝ) ^ p - ((j + k : ℕ) : ℝ) ^ p)|
      = |(E j - κ * (j : ℝ) - b * (j : ℝ) ^ p) +
         (E k - κ * (k : ℝ) - b * (k : ℝ) ^ p) -
         (E (j + k) - κ * ((j + k : ℕ) : ℝ) - b * ((j + k : ℕ) : ℝ) ^ p)| := by rw [hsplit]
    _ ≤ |E j - κ * (j : ℝ) - b * (j : ℝ) ^ p| +
        |E k - κ * (k : ℝ) - b * (k : ℝ) ^ p| +
        |E (j + k) - κ * ((j + k : ℕ) : ℝ) - b * ((j + k : ℕ) : ℝ) ^ p| := htri _ _ _
    _ ≤ δ * (j : ℝ) ^ p + δ * (k : ℝ) ^ p + δ * ((j + k : ℕ) : ℝ) ^ p := by linarith
    _ ≤ δ * (j : ℝ) ^ p + δ * (j : ℝ) ^ p + δ * ((2 : ℝ) ^ p * (j : ℝ) ^ p) := by
        have h1 : δ * (k : ℝ) ^ p ≤ δ * (j : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left hkp hδ.le
        have h2 : δ * ((j + k : ℕ) : ℝ) ^ p ≤ δ * ((2 : ℝ) ^ p * (j : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left hjkp hδ.le
        linarith
    _ = δ * (2 + (2 : ℝ) ^ p) * (j : ℝ) ^ p := by ring
    _ = ε * (j : ℝ) ^ p := by rw [hδε]

end RoundDrop
