-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

theorem vector_density {H : Type} [NormedAddCommGroup H] {m : ℕ}
    (f g : Fin m → H) {δ : ℝ} (hd : 0 < δ) :
    (∑ i, ‖f i‖ ^ 2) ≤ (1+δ) * (∑ i, ‖g i‖ ^ 2) +
      (1 + δ⁻¹) * (∑ i, ‖f i - g i‖ ^ 2) := by
  have hinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hd)
  have hpoint : ∀ i : Fin m,
      ‖f i‖ ^ 2 ≤ (1 + δ) * ‖g i‖ ^ 2 + (1 + δ⁻¹) * ‖f i - g i‖ ^ 2 := by
    intro i
    have htri : ‖f i‖ ≤ ‖f i - g i‖ + ‖g i‖ := by
      calc
        ‖f i‖ = ‖f i - g i + g i‖ := by rw [sub_add_cancel]
        _ ≤ ‖f i - g i‖ + ‖g i‖ := norm_add_le _ _
    have hsq : ‖f i‖ ^ 2 ≤ (‖f i - g i‖ + ‖g i‖) ^ 2 := by
      nlinarith [norm_nonneg (f i), htri]
    have hnonneg : 0 ≤ δ⁻¹ * (‖f i - g i‖ - δ * ‖g i‖) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hd.le) (sq_nonneg _)
    have heq : δ⁻¹ * (‖f i - g i‖ - δ * ‖g i‖) ^ 2 =
        (1 + δ) * ‖g i‖ ^ 2 + (1 + δ⁻¹) * ‖f i - g i‖ ^ 2 -
          (‖f i - g i‖ + ‖g i‖) ^ 2 := by
      calc
        δ⁻¹ * (‖f i - g i‖ - δ * ‖g i‖) ^ 2
            = δ⁻¹ * ‖f i - g i‖ ^ 2 - 2 * (δ * δ⁻¹) * ‖f i - g i‖ * ‖g i‖ +
                δ * (δ * δ⁻¹) * ‖g i‖ ^ 2 := by ring
        _ = δ⁻¹ * ‖f i - g i‖ ^ 2 - 2 * 1 * ‖f i - g i‖ * ‖g i‖ +
              δ * 1 * ‖g i‖ ^ 2 := by rw [hinv]
        _ = (1 + δ) * ‖g i‖ ^ 2 + (1 + δ⁻¹) * ‖f i - g i‖ ^ 2 -
              (‖f i - g i‖ + ‖g i‖) ^ 2 := by ring
    linarith
  calc
    (∑ i, ‖f i‖ ^ 2) ≤ ∑ i, ((1 + δ) * ‖g i‖ ^ 2 + (1 + δ⁻¹) * ‖f i - g i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = (∑ i, (1 + δ) * ‖g i‖ ^ 2) + (∑ i, (1 + δ⁻¹) * ‖f i - g i‖ ^ 2) :=
      Finset.sum_add_distrib
    _ = (1 + δ) * (∑ i, ‖g i‖ ^ 2) + (1 + δ⁻¹) * (∑ i, ‖f i - g i‖ ^ 2) := by
      simp only [Finset.mul_sum]

theorem small_relative_error {p : ℝ} (hp : p < 1) (f : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n →
      f n ≤ ε*n + M*(n:ℝ)^p) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, f n ≤ η*n := by
  intro η hη
  have hε : 0 < η / 2 := half_pos hη
  obtain ⟨M, hM⟩ := h (η / 2) hε
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have h2 : ∀ᶠ n : ℕ in atTop, M / (η / 2) ≤ (n : ℝ) ^ (1 - p) :=
    htend.eventually (Filter.eventually_ge_atTop (M / (η / 2)))
  refine (h1.and h2).mono fun n ⟨hn1, hn2⟩ => ?_
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hM_le : M ≤ (n : ℝ) ^ (1 - p) * (η / 2) := (div_le_iff₀ hε).mp hn2
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ p := Real.rpow_nonneg hn_pos.le p
  have hrpow : (n : ℝ) ^ p * (n : ℝ) ^ (1 - p) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    have hp1 : p + (1 - p) = 1 := by ring
    rw [hp1, Real.rpow_one]
  have hMp : M * (n : ℝ) ^ p ≤ (η / 2) * (n : ℝ) := by
    have hmul : M * (n : ℝ) ^ p ≤ ((n : ℝ) ^ (1 - p) * (η / 2)) * (n : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right hM_le hrpow_nonneg
    calc
      M * (n : ℝ) ^ p ≤ ((n : ℝ) ^ (1 - p) * (η / 2)) * (n : ℝ) ^ p := hmul
      _ = (η / 2) * ((n : ℝ) ^ p * (n : ℝ) ^ (1 - p)) := by ring
      _ = (η / 2) * (n : ℝ) := by rw [hrpow]
  calc
    f n ≤ (η / 2) * (n : ℝ) + M * (n : ℝ) ^ p := hM n hn1
    _ ≤ (η / 2) * (n : ℝ) + (η / 2) * (n : ℝ) := by linarith
    _ = η * (n : ℝ) := by ring

end RoundDrop
