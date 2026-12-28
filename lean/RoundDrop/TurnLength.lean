-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TurnClip

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Splice Splice.AlignedMask SpinFrame
namespace Turning
variable {d : Dim} {w : ℝ} {p m : Direction} {Q : Window d} {x : Space d}

lemma large_direction (hp : ‖p‖ = 1) (h : 1 - ‖m‖ ≤ 1/w)
    (hfar : 4/w < ‖m+p‖) : 1/2 < ‖m‖ := by
  linarith [norm_add_le m p,show 4/w = 4*(1/w) by ring]

lemma sat_near (hm : ‖m‖ ≤ 1) (hl : 1/2 < ‖m‖) :
    ‖m - sat m‖ = 1 - ‖m‖ := by
  have hs := scale_sat m
  rw [AlignedMask.scale,max_eq_right hl.le] at hs
  have he : m - sat m = (‖m‖ - 1) • sat m := by rw [sub_smul,one_smul,hs]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hm),
    (sat_direction hl).1,(sat_direction hl).2,mul_one,neg_sub]

lemma target_unit (hw : 0 < w) (hp : ‖p‖ = 1) (hm : ‖m‖ ≤ 1)
    (h : 1 - ‖m‖ ≤ 1/w) (hfar : 4/w < ‖m+p‖) : ‖target w p m‖ = 1 := by
  have hl := large_direction hp h hfar
  have hn : ‖sat m‖ = 1 := by rw [(sat_direction hl).1,(sat_direction hl).2]
  have hdiff := norm_le_norm_sub_add (m+p) (sat m+p)
  rw [add_sub_add_right_eq_sub,sat_near hm hl] at hdiff
  have ha : 2*(1/w) ≤ ‖sat m + p‖ := by
    linarith [show 4/w = 4*(1/w) by ring,show 0 < 1/w by positivity]
  apply clip_unit (by positivity : 0 < 1/w)
  change 1/w ≤ ‖pauliProject (sat m) (baseSpinor p)‖
  have hz := pauliProject_norm_sq_of_unit hn (baseSpinor_norm hp)
  rw [baseSpinor_bloch hp] at hz
  have hpar := parallelogram_law_with_norm ℝ (sat m) p
  rw [hn,hp] at hpar
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hpar,hz,pow_le_pow_left₀ (by positivity) ha 2]

lemma target_inner (hw : 0 < w) (p : Direction) (hl : 1/2 < ‖m‖) :
    0 ≤ ⟪baseSpinor p, target w p m⟫_ℝ := by
  have hn : ‖sat m‖ = 1 := by rw [(sat_direction hl).1,(sat_direction hl).2]
  have hz := Pieces.pauli_contract _ hn (baseSpinor p)
  rw [norm_sub_sq_real] at hz
  rw [target,clip,real_inner_smul_right]
  apply mul_nonneg (by positivity)
  change 0 ≤ ⟪baseSpinor p, pauliProject (sat m) (baseSpinor p)⟫_ℝ
  linarith only [hz,sq_nonneg ‖pauliProject (sat m) (baseSpinor p)‖]

def path (t : ℝ) (v z : Spinor) := (1-t) • v + t • z

lemma path_large {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {v z : Spinor}
    (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (ha : 0 ≤ ⟪v,z⟫_ℝ) : 1/2 ≤ ‖path t v z‖ := by
  have h := ht.1
  have h' := sub_nonneg.mpr ht.2
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [path,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_of_nonneg h',Real.norm_of_nonneg h,hv,hz]
  linarith only [sq_nonneg (t-1/2),mul_nonneg h' (mul_nonneg h ha)]

end Turning

end RoundDrop
