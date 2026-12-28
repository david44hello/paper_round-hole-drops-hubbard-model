-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityDifference
public import RoundDrop.RigidityChannels

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals
open HubbardSurface.Sec1

variable {d : Dim} {τ : ℝ}

def rad (x : Space d) := 2*Real.pi*‖x‖

lemma rad_nn (x : Space d) : 0 ≤ rad x := by unfold rad; positivity

def root (τ : ℝ) (x : Space d) := max τ (high x)
def ratio (a : Mode d) (τ : ℝ) (x : Space d) : ℂ := (root τ x)⁻¹ • symbol a x
def bound (d : Dim) (τ : ℝ) := 1 + (1 + Real.sqrt (kappaConst d))/τ

lemma root_pos (hτ : 0 < τ) (x : Space d) : 0 < root τ x := hτ.trans_le (le_max_left _ _)

lemma ratio_cont (a : Mode d) (hτ : 0 < τ) : Continuous (ratio a τ) := by
  have hc : Continuous (symbol a) := by cases a <;> unfold symbol <;> fun_prop
  have hr : Continuous (root (d := d) τ) := by unfold root high OptimalBalls.kin; fun_prop
  exact (hr.inv₀ (fun x => (root_pos hτ x).ne')).smul hc

lemma root_cancel (a : Mode d) (hτ : 0 < τ) (x : Space d) :
    root τ x • ratio a τ x = symbol a x := smul_inv_smul₀ (root_pos hτ x).ne' _

lemma one_bound (d : Dim) (hτ : 0 < τ) : 1 ≤ bound d τ :=
  le_add_of_nonneg_right (by positivity)

lemma sym_bound (a : Mode d) (x : Space d) : ‖symbol a x‖ ≤ 1 + rad x := by
  cases a with
  | none => simpa [symbol] using rad_nn x
  | some i =>
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    simp only [symbol,rad,RCLike.norm_conj,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (by positivity)

lemma high_sq (x : Space d) : high x ^ 2 = max (rad x ^ 2 - kappaConst d) 0 :=
  Real.sq_sqrt (le_max_right _ _)

lemma high_le (x : Space d) : high x ≤ rad x := by
  have hh : 0 ≤ high x := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ hh (rad_nn x),high_sq]
  exact max_le (sub_le_self _ (kappaConst_pos d).le) (sq_nonneg _)

lemma rad_le (x : Space d) : rad x ≤ high x + Real.sqrt (kappaConst d) := by
  have hh : 0 ≤ high x := Real.sqrt_nonneg _
  have hb : rad x ^ 2 - kappaConst d ≤ high x ^ 2 := by rw [high_sq]; exact le_max_left _ _
  nlinarith only [hb,rad_nn x,hh,Real.sqrt_nonneg (kappaConst d),
    Real.sq_sqrt (kappaConst_pos d).le,mul_nonneg hh (Real.sqrt_nonneg (kappaConst d))]

lemma ratio_bound (a : Mode d) (hτ : 0 < τ) (x : Space d) :
    ‖ratio a τ x‖ ≤ bound d τ := by
  rw [ratio,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (root_pos hτ x)),
    inv_mul_le_iff₀ (root_pos hτ x),bound,mul_add,mul_one]
  have he : 1+Real.sqrt (kappaConst d) ≤ root τ x * ((1+Real.sqrt (kappaConst d))/τ) :=
    (mul_div_cancel₀ (1+Real.sqrt (kappaConst d)) hτ.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_left τ (high x)) (by positivity))
  linarith only [he,sym_bound a x,rad_le x,show high x ≤ root τ x from le_max_right _ _]

lemma sym_first (a : Mode d) (x t : Space d) :
    ‖Δ₁ (symbol a x) (symbol a (x+t))‖ ≤ 2 * rad t := by
  cases a with
  | none => simpa [symbol,Δ₁] using rad_nn t
  | some i =>
    have he : Δ₁ (symbol (some i) x) (symbol (some i) (x+t)) = symbol (some i) t := by
      simp only [Δ₁,symbol,PiLp.add_apply,mul_add,Complex.ofReal_add,add_mul,map_add,add_sub_cancel_left]
    rw [he]
    refine le_trans ?_ (le_mul_of_one_le_left (rad_nn t) (by norm_num : (1:ℝ) ≤ 2))
    simp only [symbol,rad,RCLike.norm_conj,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le t i) (by positivity)

lemma sym_second (a : Mode d) (x t : Space d) :
    Δ₂ (symbol a x) (symbol a (x+t)) (symbol a (x+t+t)) = 0 := by
  cases a <;> simp [symbol,Δ₂,Δ₁]
  ring

end Rigidity
end RoundDrop
