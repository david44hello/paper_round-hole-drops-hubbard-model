-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityRoot

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals
open HubbardSurface.Sec1

variable {d : Dim} {τ J : ℝ}

def Large (J : ℝ) (x : Space d) :=
  J ≤ high x ∧ Real.sqrt (kappaConst d) ≤ high x

lemma Large.square {x : Space d} (h : Large J x) (hj : 1 ≤ J) (ht : τ ≤ 1) :
    root τ x ^ 2 = rad x ^ 2 - kappaConst d := by
  have hx := ht.trans (hj.trans h.1)
  have he : 0 < high x := zero_lt_one.trans_le (hj.trans h.1)
  rw [root,max_eq_right hx,high_sq]
  have hpos := pow_pos he 2
  rw [high_sq] at hpos
  exact max_eq_left (le_of_not_ge fun hh => (lt_irrefl (0:ℝ)) (hpos.trans_le (max_le hh le_rfl)))

lemma Large.first {x : Space d} (h : Large J x) {t : Space d} (h' : Large J (x+t))
    (hj : 1 ≤ J) (ht : τ ≤ 1) :
    ‖Δ₁ (root τ x) (root τ (x+t))‖ ≤ 2 * rad t := by
  have hb : |rad (x+t)-rad x| ≤ rad t := by
    unfold rad
    rw [← mul_sub,abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans_eq (by rw [add_sub_cancel_left]))
      (by positivity)
  have hx : 0 < root τ x := zero_lt_one.trans_le (hj.trans (h.1.trans (le_max_right _ _)))
  have hy : 0 < root τ (x+t) := zero_lt_one.trans_le (hj.trans (h'.1.trans (le_max_right _ _)))
  have hsum : rad (x+t)+rad x ≤ (root τ (x+t)+root τ x)*2 := by
    unfold root
    linarith only [h.2,h'.2,rad_le x,rad_le (x+t),le_max_right τ (high x),le_max_right τ (high (x+t))]
  apply le_of_mul_le_mul_left _ (add_pos hy hx)
  rw [Δ₁,Real.norm_eq_abs,← abs_of_pos (add_pos hy hx),← abs_mul,← sq_sub_sq,
    h.square hj ht,h'.square hj ht,sub_sub_sub_cancel_right,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (rad_nn _) (rad_nn _)),abs_of_pos (add_pos hy hx),← mul_assoc]
  exact mul_le_mul hsum hb (abs_nonneg _) (by positivity)

lemma Large.second {x t : Space d} (h : Large J x) (h' : Large J (x+t))
    (h'' : Large J (x+t+t)) (hj : 1 ≤ J) (ht : τ ≤ 1) :
    Δ₂ (root τ x ^ 2) (root τ (x+t) ^ 2) (root τ (x+t+t) ^ 2) = 2 * rad t ^ 2 := by
  rw [h.square hj ht,h'.square hj ht,h''.square hj ht]
  simp only [Δ₂,Δ₁,rad,mul_pow,norm_add_sq_real,inner_add_left,real_inner_self_eq_norm_sq]
  ring

lemma far_difference (a : Mode d) (ht : 0 < τ) (ht' : τ ≤ 1) (x t : Space d)
    (hj : 1 ≤ J) (h0 : Large J x) (h1 : Large J (x+t)) (h2 : Large J (x+t+t))
    (h3 : Large J (x+t+t+t)) :
    high x * ‖Δ₃ (ratio a τ x) (ratio a τ (x+t)) (ratio a τ (x+t+t))
      (ratio a τ (x+t+t+t))‖ ≤ 72 * bound d τ * (2*rad t)^3 / J^2 := by
  have hp : 0 < J := zero_lt_one.trans_le hj
  have d0 := h0.first h1 hj ht'
  have d1 := h1.first h2 hj ht'
  have d2 := h2.first h3 hj ht'
  have q0 := h0.second h1 h2 hj ht'
  have q1 := h1.second h2 h3 hj ht'
  have he : ‖2 * rad t ^ 2‖ ≤ (2 * rad t)^2 := by
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith
  have j0 : J ≤ root τ x := h0.1.trans (le_max_right τ _)
  have j1 : J ≤ root τ (x+t) := h1.1.trans (le_max_right τ _)
  have j2 : J ≤ root τ (x+t+t) := h2.1.trans (le_max_right τ _)
  have j3 : J ≤ root τ (x+t+t+t) := h3.1.trans (le_max_right τ _)
  have r0 := root_two hp j0 j2 d0 d1 (by rw [q0]; exact he)
  have r1 := root_two hp j1 j3 d1 d2 (by rw [q1]; exact he)
  have r2 := root_three hp j0 j3 d0 d2 r0 r1 (q0.trans q1.symm)
  have m2 := ratio_one (a := ratio a τ (x+t+t)) hp j2 (one_bound d ht)
    (ratio_bound a ht (x+t+t+t)) d2 (by simp only [root_cancel a ht]; exact sym_first a _ _)
  have m1 := ratio_two (a := ratio a τ (x+t)) hp j1 (ratio_bound a ht (x+t+t+t)) d1 r1 m2
    (by simp only [root_cancel a ht]; exact sym_second a _ _)
  refine le_trans (mul_le_mul_of_nonneg_right (show high x ≤ root τ x from le_max_right _ _)
    (norm_nonneg _)) (ratio_three hp j0 (ratio_bound a ht _) d0 r0 r2 m2 m1 ?_)
  simp only [root_cancel a ht,Δ₃,sym_second,sub_self]

end Rigidity
end RoundDrop
