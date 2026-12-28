-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity


/-! Discrete product estimates for a square root of a quadratic polynomial
and an affine function divided by that root. -/

variable {E : Type} [NormedAddCommGroup E]

def Δ₁ (a b : E) := b - a
def Δ₂ (a b c : E) := Δ₁ b c - Δ₁ a b
def Δ₃ (a b c d : E) := Δ₂ b c d - Δ₂ a b c

variable {r s t u L₀ D M : ℝ}

lemma root_two (hL : 0 < L₀) (hr : L₀ ≤ r) (ht : L₀ ≤ t)
    (hrs : ‖Δ₁ r s‖ ≤ D) (hst : ‖Δ₁ s t‖ ≤ D)
    (he : ‖Δ₂ (r^2) (s^2) (t^2)‖ ≤ D^2) :
    ‖Δ₂ r s t‖ ≤ 4 * D^2 / L₀ := by
  have hid : (r+t) * Δ₂ r s t = Δ₂ (r^2) (s^2) (t^2) - 2 * Δ₁ r s * Δ₁ s t := by
    unfold Δ₂ Δ₁
    ring
  rw [le_div_iff₀' hL]
  refine le_trans (mul_le_mul_of_nonneg_right (show L₀ ≤ r+t by linarith) (norm_nonneg _)) ?_
  rw [← Real.norm_of_nonneg (show 0 ≤ r+t by linarith),← norm_mul,hid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hm := mul_le_mul hrs hst (norm_nonneg _) ((norm_nonneg _).trans hrs)
  nlinarith only [he,hm,sq_nonneg D]

lemma root_three (hL : 0 < L₀) (hr : L₀ ≤ r) (hu : L₀ ≤ u)
    (hrs : ‖Δ₁ r s‖ ≤ D) (htu : ‖Δ₁ t u‖ ≤ D)
    (ha : ‖Δ₂ r s t‖ ≤ 4 * D^2 / L₀) (hb : ‖Δ₂ s t u‖ ≤ 4 * D^2 / L₀)
    (he : Δ₂ (r^2) (s^2) (t^2) = Δ₂ (s^2) (t^2) (u^2)) :
    ‖Δ₃ r s t u‖ ≤ 24 * D^3 / L₀^2 := by
  have hid : (r+u) * Δ₃ r s t u = -(3 * (Δ₁ r s * Δ₂ s t u + Δ₂ r s t * Δ₁ t u)) := by
    unfold Δ₃ Δ₂ Δ₁ at *
    linear_combination -he
  rw [show 24*D^3/L₀^2 = (3 * (D * (4*D^2/L₀) + (4*D^2/L₀)*D)) / L₀ by ring,
    le_div_iff₀' hL]
  refine le_trans (mul_le_mul_of_nonneg_right (show L₀ ≤ r+u by linarith) (norm_nonneg _)) ?_
  rw [← Real.norm_of_nonneg (show 0 ≤ r+u by linarith),← norm_mul,hid,norm_neg,norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by norm_num)
  rw [norm_mul,norm_mul]
  have hd := (norm_nonneg _).trans hrs
  gcongr

variable [NormedSpace ℝ E] {a b c e : E}

lemma ratio_one (hL : 0 < L₀) (hr : L₀ ≤ r) (hM : 1 ≤ M) (hb : ‖b‖ ≤ M)
    (hrs : ‖Δ₁ r s‖ ≤ D) (he : ‖Δ₁ (r • a) (s • b)‖ ≤ D) :
    ‖Δ₁ a b‖ ≤ 2 * M * D / L₀ := by
  have hid : r • Δ₁ a b = Δ₁ (r • a) (s • b) - Δ₁ r s • b := by unfold Δ₁; module
  rw [le_div_iff₀' hL]
  refine le_trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) ?_
  rw [← Real.norm_of_nonneg (hL.le.trans hr),← norm_smul,hid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have hd := (norm_nonneg _).trans hrs
  nlinarith only [he, mul_le_mul hrs hb (norm_nonneg _) hd,
    mul_le_mul_of_nonneg_right hM hd]

lemma ratio_two (hL : 0 < L₀) (hr : L₀ ≤ r) (hc : ‖c‖ ≤ M)
    (hrs : ‖Δ₁ r s‖ ≤ D) (hrt : ‖Δ₂ r s t‖ ≤ 4 * D^2 / L₀)
    (hbc : ‖Δ₁ b c‖ ≤ 2*M*D/L₀) (he : Δ₂ (r • a) (s • b) (t • c) = 0) :
    ‖Δ₂ a b c‖ ≤ 8 * M * D^2 / L₀^2 := by
  have hid : r • Δ₂ a b c = -((2 * Δ₁ r s) • Δ₁ b c + Δ₂ r s t • c) := by
    rw [eq_neg_iff_add_eq_zero,← he]
    unfold Δ₂ Δ₁
    module
  rw [show 8*M*D^2/L₀^2 = (2*D*(2*M*D/L₀)+(4*D^2/L₀)*M)/L₀ by ring, le_div_iff₀' hL]
  refine le_trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) ?_
  rw [← Real.norm_of_nonneg (hL.le.trans hr),← norm_smul,hid,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hd := (norm_nonneg _).trans hrs
  gcongr

lemma ratio_three (hL : 0 < L₀) (hr : L₀ ≤ r) (he' : ‖e‖ ≤ M)
    (hrs : ‖Δ₁ r s‖ ≤ D) (hrt : ‖Δ₂ r s t‖ ≤ 4 * D^2 / L₀)
    (hru : ‖Δ₃ r s t u‖ ≤ 24*D^3/L₀^2)
    (hce : ‖Δ₁ c e‖ ≤ 2*M*D/L₀) (hbe : ‖Δ₂ b c e‖ ≤ 8*M*D^2/L₀^2)
    (he : Δ₃ (r • a) (s • b) (t • c) (u • e) = 0) :
    r * ‖Δ₃ a b c e‖ ≤ 72*M*D^3/L₀^2 := by
  have hid : r • Δ₃ a b c e =
      -((3 * Δ₁ r s) • Δ₂ b c e + (3 * Δ₂ r s t) • Δ₁ c e + Δ₃ r s t u • e) := by
    rw [eq_neg_iff_add_eq_zero,← he]
    unfold Δ₃ Δ₂ Δ₁
    module
  rw [← Real.norm_of_nonneg (hL.le.trans hr),← norm_smul,hid,norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,norm_mul,norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  have hd := (norm_nonneg _).trans hrs
  calc
    _ ≤ 3 * D * (8*M*D^2/L₀^2) + 3 * (4*D^2/L₀) * (2*M*D/L₀) + 24*D^3/L₀^2*M := by
      gcongr
    _ = _ := by ring

end Rigidity
end RoundDrop
