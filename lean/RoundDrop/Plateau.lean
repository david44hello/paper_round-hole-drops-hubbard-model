-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- A flat part of an ordered eigenvalue sequence creates a linear
segment of all the partial sums up to both ends of that interval. -/
theorem plateau_affine (e : ℕ → ℝ) (he : Monotone e) (j i : ℕ)
    (hj : 1 ≤ j) (hi : e i = e (j-1)) :
    let m := min i (2*j)
    (∑ k ∈ Finset.range m, e k) =
      (∑ k ∈ Finset.range j, e k) + ((m:ℝ) - j) * e (j-1) := by
  dsimp only
  generalize hm_def : min i (2 * j) = m
  rcases le_total m j with hmj | hjm
  · have him : i = m := by
      rcases le_total i (2 * j) with hle | hle
      · rw [← hm_def, min_eq_left hle]
      · rw [← hm_def, min_eq_right hle] at hmj
        omega
    have hsplit : ∑ k ∈ Finset.range j, e k =
        (∑ k ∈ Finset.range m, e k) + ∑ k ∈ Finset.range (j - m), e (m + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hmj]
      exact Finset.sum_range_add e m (j - m)
    have htail : ∑ k ∈ Finset.range (j - m), e (m + k) = ((j - m : ℕ) : ℝ) * e (j - 1) := by
      calc ∑ k ∈ Finset.range (j - m), e (m + k)
          = ∑ _k ∈ Finset.range (j - m), e (j - 1) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_range] at hk
              have hle1 : e (m + k) ≤ e (j - 1) := he (by omega)
              have hle2 : e (j - 1) ≤ e (m + k) := by
                rw [← hi]
                exact he (by omega)
              exact le_antisymm hle1 hle2
        _ = ((j - m : ℕ) : ℝ) * e (j - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsplit, htail, Nat.cast_sub hmj]
    ring
  · have hmi : m ≤ i := by
      rw [← hm_def]
      exact min_le_left i (2 * j)
    have hsplit : ∑ k ∈ Finset.range m, e k =
        (∑ k ∈ Finset.range j, e k) + ∑ k ∈ Finset.range (m - j), e (j + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjm]
      exact Finset.sum_range_add e j (m - j)
    have htail : ∑ k ∈ Finset.range (m - j), e (j + k) = ((m - j : ℕ) : ℝ) * e (j - 1) := by
      calc ∑ k ∈ Finset.range (m - j), e (j + k)
          = ∑ _k ∈ Finset.range (m - j), e (j - 1) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_range] at hk
              have hle1 : e (j + k) ≤ e (j - 1) := by
                rw [← hi]
                exact he (by omega)
              have hle2 : e (j - 1) ≤ e (j + k) := he (by omega)
              exact le_antisymm hle1 hle2
        _ = ((m - j : ℕ) : ℝ) * e (j - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsplit, htail, Nat.cast_sub hjm]

theorem plateau_card (e : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j)
    (δ : ℝ) (hd : 0 < δ) (hl : δ < 1) (hb : 1 ≤ δ * j)
    (h : ∀ i, e i = e (j-1) →
      |((min i (2*j) : ℕ) : ℝ) / j - 1| < δ) :
    ∃ S : Finset ℕ, (∀ i, i ∈ S ↔ e i = e (j-1)) ∧
      (S.card : ℝ) ≤ (3*δ) * j := by
  classical
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ∀ i, e i = e (j - 1) → i < 2 * j := by
    intro i hi
    by_contra hlt_i
    have hge : 2 * j ≤ i := by omega
    have h1 := h i hi
    rw [min_eq_right hge] at h1
    have hval : ((2 * j : ℕ) : ℝ) / (j : ℝ) - 1 = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ (2 : ℝ) (ne_of_gt hj_pos)]
      norm_num
    rw [hval, abs_one] at h1
    linarith
  have hdist : ∀ i, e i = e (j - 1) → |(i : ℝ) - (j : ℝ)| < δ * (j : ℝ) := by
    intro i hi
    have hi_le : i ≤ 2 * j := le_of_lt (hlt i hi)
    have h1 := h i hi
    rw [min_eq_left hi_le] at h1
    have h2 : |(i : ℝ) / (j : ℝ) - 1| * (j : ℝ) < δ * (j : ℝ) :=
      mul_lt_mul_of_pos_right h1 hj_pos
    have h3 : |(i : ℝ) - (j : ℝ)| = |(i : ℝ) / (j : ℝ) - 1| * (j : ℝ) := by
      calc |(i : ℝ) - (j : ℝ)|
          = |((i : ℝ) / (j : ℝ) - 1) * (j : ℝ)| := by
              rw [sub_mul, one_mul, div_mul_cancel₀ (i : ℝ) (ne_of_gt hj_pos)]
        _ = |(i : ℝ) / (j : ℝ) - 1| * |(j : ℝ)| := abs_mul _ _
        _ = |(i : ℝ) / (j : ℝ) - 1| * (j : ℝ) := by rw [abs_of_pos hj_pos]
    rwa [← h3] at h2
  let S : Finset ℕ := (Finset.range (2 * j)).filter fun i => e i = e (j - 1)
  have hmem : ∀ i, i ∈ S ↔ e i = e (j - 1) := by
    intro i
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hi => hi.2, fun hi => ⟨hlt i hi, hi⟩⟩
  refine ⟨S, hmem, ?_⟩
  have hS_ne : S.Nonempty := ⟨j - 1, (hmem (j - 1)).mpr rfl⟩
  let a := S.min' hS_ne
  let b := S.max' hS_ne
  have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
  have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
  have hab : a ≤ b := Finset.min'_le S b hb_mem
  have hsub : S ⊆ Finset.Icc a b := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  have hcard_le : S.card ≤ b + 1 - a := by
    have hcard := Finset.card_le_card hsub
    rwa [Nat.card_Icc] at hcard
  have hcard_nat : S.card + a ≤ b + 1 := by omega
  have hcard_real : (S.card : ℝ) + (a : ℝ) ≤ (b : ℝ) + 1 := by
    have hcast : ((S.card + a : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  have ha_dist : |(a : ℝ) - (j : ℝ)| < δ * (j : ℝ) := hdist a ((hmem a).mp ha_mem)
  have hb_dist : |(b : ℝ) - (j : ℝ)| < δ * (j : ℝ) := hdist b ((hmem b).mp hb_mem)
  have ha_lower : -(δ * (j : ℝ)) < (a : ℝ) - (j : ℝ) := (abs_lt.mp ha_dist).1
  have hb_upper : (b : ℝ) - (j : ℝ) < δ * (j : ℝ) := (abs_lt.mp hb_dist).2
  rw [mul_assoc]
  linarith

end RoundDrop
