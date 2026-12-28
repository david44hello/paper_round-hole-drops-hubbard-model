-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

private lemma pow_le_pow_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    have ih := pow_le_pow_nonneg ha hab n
    exact mul_le_mul ih hab ha (le_trans (pow_nonneg ha n) ih)

private lemma pow_sub_pow_le {r x : ℝ} (hr : 0 ≤ r) (hrx : r ≤ x) :
    ∀ k : ℕ, x ^ (k + 1) - r ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * (x - r) * x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_pow_le hr hrx k
    have hx : 0 ≤ x := le_trans hr hrx
    have hxk : 0 ≤ x ^ k := pow_nonneg hx k
    have hxr : 0 ≤ x - r := sub_nonneg.mpr hrx
    have h1 : x ^ (k + 1 + 1) - r ^ (k + 1 + 1) =
        (x - r) * x ^ (k + 1) + r * (x ^ (k + 1) - r ^ (k + 1)) := by
      rw [pow_succ x (k + 1), pow_succ r (k + 1)]
      ring
    have h2 : r * (x ^ (k + 1) - r ^ (k + 1)) ≤
        r * (((k + 1 : ℕ) : ℝ) * (x - r) * x ^ k) :=
      mul_le_mul_of_nonneg_left ih hr
    have h3 : r * (((k + 1 : ℕ) : ℝ) * (x - r) * x ^ k) ≤
        x * (((k + 1 : ℕ) : ℝ) * (x - r) * x ^ k) :=
      mul_le_mul_of_nonneg_right hrx
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg (k + 1)) hxr) hxk)
    have h4 : (x - r) * x ^ (k + 1) + x * (((k + 1 : ℕ) : ℝ) * (x - r) * x ^ k) =
        ((k + 1 + 1 : ℕ) : ℝ) * (x - r) * x ^ (k + 1) := by
      rw [pow_succ x k]
      push_cast
      ring
    linarith

private lemma rpow_inv_pow {y : ℝ} (hy : 0 ≤ y) {d : ℕ} (hd : d ≠ 0) :
    (y ^ (1 / (d : ℝ))) ^ d = y := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  have hmul : (1 / (d : ℝ)) * (d : ℝ) = 1 := by
    calc (1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) / (d : ℝ) := by ring
      _ = 1 := div_self hd_ne
  rw [hmul, Real.rpow_one]

private lemma le_rpow_inv_of_pow_le {M y : ℝ} (hM : 0 ≤ M) {d : ℕ} (hd : d ≠ 0)
    (h : M ^ d ≤ y) : M ≤ y ^ (1 / (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hinv_nonneg : 0 ≤ 1 / (d : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg d)
  have hstep : (M ^ d) ^ (1 / (d : ℝ)) ≤ y ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hM d) h hinv_nonneg
  have hleft : (M ^ d) ^ (1 / (d : ℝ)) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
    have hmul : (d : ℝ) * (1 / (d : ℝ)) = 1 := by
      calc (d : ℝ) * (1 / (d : ℝ)) = (d : ℝ) / (d : ℝ) := by ring
        _ = 1 := div_self hd_ne
    rw [hmul, Real.rpow_one]
  rwa [hleft] at hstep

/-- A fixed inward displacement of a large dilation compensates
the O(surface) mass defect. -/
theorem inward (d : ℕ) (hd : 2 ≤ d) (C : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, ∀ᶠ j : ℕ in atTop,
      ∃ r : ℝ, L ≤ r ∧ 1 ≤ r ∧ r ≤ (j:ℝ)^(1/(d:ℝ)) ∧
        ∀ m : ℝ, |m-r^d| ≤ C*r^(d-1) →
          m ≤ j ∧ (j:ℝ) - m ≤ K * ((j:ℝ)^(1/(d:ℝ)))^(d-1) := by
  refine ⟨((d : ℝ) + 1) * C,
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) zero_lt_one) hc, fun L => ?_⟩
  have hd_ne : d ≠ 0 := by omega
  have hd1 : d - 1 + 1 = d := by omega
  set M : ℝ := max L 1 + C with hM_def
  have hM_nonneg : 0 ≤ M := by
    have : (1 : ℝ) ≤ max L 1 := le_max_right L 1
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (M ^ d)
  refine Filter.eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
  set x : ℝ := (j : ℝ) ^ (1 / (d : ℝ))
  have hj_ge : M ^ d ≤ (j : ℝ) := le_trans hN (Nat.cast_le.mpr hj)
  have hMx : M ≤ x := le_rpow_inv_of_pow_le hM_nonneg hd_ne hj_ge
  have hxd : x ^ d = (j : ℝ) := rpow_inv_pow (Nat.cast_nonneg j) hd_ne
  refine ⟨x - C, ?_, ?_, ?_, fun m hm => ?_⟩
  · have : L ≤ max L 1 := le_max_left L 1
    linarith
  · have : (1 : ℝ) ≤ max L 1 := le_max_right L 1
    linarith
  · linarith
  · set r : ℝ := x - C with hr_def
    have hr1 : 1 ≤ r := by
      have : (1 : ℝ) ≤ max L 1 := le_max_right L 1
      linarith
    have hr_nonneg : 0 ≤ r := by linarith
    have hrx : r ≤ x := by linarith
    have hx_nonneg : 0 ≤ x := by linarith
    have hxr_eq : x - r = C := by linarith
    have hr_pow_le : r ^ (d - 1) ≤ x ^ (d - 1) :=
      pow_le_pow_nonneg hr_nonneg hrx (d - 1)
    obtain ⟨hm_lo, hm_hi⟩ := abs_le.mp hm
    have hrd : r ^ d = r ^ (d - 1) * r := by
      calc r ^ d = r ^ (d - 1 + 1) := by rw [hd1]
        _ = r ^ (d - 1) * r := pow_succ r (d - 1)
    have hxd_split : x ^ d = x ^ (d - 1) * x := by
      calc x ^ d = x ^ (d - 1 + 1) := by rw [hd1]
        _ = x ^ (d - 1) * x := pow_succ x (d - 1)
    constructor
    · have hrc : r + C = x := by linarith
      have h1 : r ^ d + C * r ^ (d - 1) = r ^ (d - 1) * x := by
        calc r ^ d + C * r ^ (d - 1) = r ^ (d - 1) * (r + C) := by
              rw [hrd]
              ring
          _ = r ^ (d - 1) * x := by rw [hrc]
      have h2 : r ^ (d - 1) * x ≤ x ^ (d - 1) * x :=
        mul_le_mul_of_nonneg_right hr_pow_le hx_nonneg
      linarith
    · have h_diff := pow_sub_pow_le hr_nonneg hrx (d - 1)
      rw [hd1, hxr_eq] at h_diff
      have hC_pow : C * r ^ (d - 1) ≤ C * x ^ (d - 1) :=
        mul_le_mul_of_nonneg_left hr_pow_le hc.le
      have hK : ((d : ℝ) + 1) * C * x ^ (d - 1) =
          (d : ℝ) * C * x ^ (d - 1) + C * x ^ (d - 1) := by
        ring
      linarith

end RoundDrop
