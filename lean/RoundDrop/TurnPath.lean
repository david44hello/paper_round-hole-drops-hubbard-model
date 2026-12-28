-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TurnLength
public import RoundDrop.ShellArea

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Splice Splice.AlignedMask SpinFrame
namespace Turning
variable {d : Dim} {w : ℝ} {p m : Direction} {Q : Window d} {x : Space d}

def fraction (Q : Window d) (w : ℝ) (x : Space d) : ℝ :=
  min (max (Q.depth x/w) 0) 1

lemma fraction_range (Q : Window d) (w : ℝ) (x : Space d) :
    fraction Q w x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

lemma fraction_diff (Q : Window d) (hw : 0 < w) (x y : Space d) :
    |fraction Q w x - fraction Q w y| ≤ dist x y / w := by
  have hf : LipschitzWith 1 (fun u : ℝ => min (max u 0) 1) :=
    (LipschitzWith.id.max_const 0).min_const 1
  have h := hf.dist_le_mul (Q.depth x/w) (Q.depth y/w)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos hw] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ hw.le)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (Shell.depth_lip Q).dist_le_mul x y

def rotate (Q : Window d) (w : ℝ) (p : Direction) (f : Space d → Direction) (x : Space d) :=
  clip (1/2) (path (fraction Q w x) (baseSpinor p) (target w p (f x)))

variable {f : Space d → Direction}

lemma rotate_out (hw : 0 < w) (hp : ‖p‖ = 1) (hx : Q.depth x ≤ 0) :
    rotate Q w p f x = baseSpinor p := by
  have ht : fraction Q w x = 0 := by
    rw [fraction,max_eq_right (div_nonpos_of_nonpos_of_nonneg hx hw.le),min_eq_left zero_le_one]
  rw [rotate,ht,path,zero_smul,sub_zero,one_smul,add_zero,clip,baseSpinor_norm hp,
    max_eq_left (by norm_num : (1:ℝ)/2 ≤ 1),inv_one,one_smul]

lemma rotate_in (hw : 0 < w) (hx : w < Q.depth x) (hm : 1/2 < ‖f x‖) :
    line (direction (f x)) (rotate Q w p f x) = rotate Q w p f x := by
  have ht : fraction Q w x = 1 := by
    exact min_eq_right (((one_le_div hw).mpr hx.le).trans (le_max_left _ _))
  rw [rotate,ht,path,sub_self,zero_smul,one_smul,zero_add]
  exact fixed_clip (target_fixed w p hm) _

lemma rotate_unit (Q : Window d) (hw : 0 < w) (hp : ‖p‖ = 1) (hm : ‖f x‖ ≤ 1)
    (h : 1 - ‖f x‖ ≤ 1/w) (hfar : 4/w < ‖f x+p‖) :
    ‖rotate Q w p f x‖ = 1 :=
  clip_unit (by norm_num : (0:ℝ)<1/2) (path_large (fraction_range Q w x)
    (baseSpinor_norm hp) (target_unit hw hp hm h hfar)
    (target_inner hw p (large_direction hp h hfar)))

lemma path_diff {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (b : ℝ) {v : Spinor} (hv : ‖v‖ = 1)
    (z : Spinor) {y : Spinor} (hy : ‖y‖ ≤ 1) :
    ‖path a v z - path b v y‖ ≤ 2*|a-b| + ‖z-y‖ := by
  have he : path a v z - path b v y = (a-b) • (y-v) + a • (z-y) := by
    simp only [path,sub_smul,smul_sub,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg ha.1,mul_comm 2]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [norm_sub_le y v]) (abs_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) ha.2)

lemma rotate_diff (Q : Window d) (hw : 0 < w) (hp : ‖p‖ = 1) (f : Space d → Direction)
    (x y : Space d) :
    ‖rotate Q w p f x - rotate Q w p f y‖ ≤ 8/w * dist x y + 16*w * ‖f x - f y‖ := by
  have ht : ‖target w p (f y)‖ ≤ 1 := clip_le (by positivity : 0 < 1/w) _
  refine (clip_sub (by norm_num : (0:ℝ) < 1/2) _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((path_diff (fraction_range Q w x) (fraction Q w y) (baseSpinor_norm hp)
      (target w p (f x)) ht).trans
      (add_le_add (mul_le_mul_of_nonneg_left (fraction_diff Q hw x y) (by norm_num : (0:ℝ)≤2))
        (target_diff hw hp _ _))) (by norm_num : (0:ℝ) ≤ 2/(1/2))).trans_eq ?_
  ring

end Turning

end RoundDrop
