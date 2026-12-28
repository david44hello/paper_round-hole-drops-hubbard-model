-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesRim
public import RoundDrop.Geometry
public import OptimalBalls.Upper

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set OptimalBalls HubbardSurface.Sec1

section
variable {n : ℕ}

/- We need the perimeter change of variables only for the ball. The
numbered-lemmas module also imports the whole lower-bound argument.
Here is the test-field calculation directly with the basic definitions. -/
private lemma div_scale {φ : E n → E n} (hφ : ContDiff ℝ 1 φ) (a : ℝ) (y : E n) :
    divergence (fun x => φ (a • x)) y = a * divergence φ (a • y) := by
  have hs : HasFDerivAt (fun x : E n => a • x) (a • ContinuousLinearMap.id ℝ (E n)) y :=
    (hasFDerivAt_id y).const_smul a
  have h := ((hφ.differentiable one_ne_zero (a • y)).hasFDerivAt).comp y hs
  unfold divergence pd
  rw [show (fun x => φ (a • x)) = φ ∘ (fun x => a • x) by rfl, h.fderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (fderiv ℝ φ (a • y) (a • EuclideanSpace.single i (1:ℝ))) i = _
  rw [map_smul]
  rfl

open scoped Pointwise in
private lemma perimeter_scale_le (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (S : Set (E n)) :
    perimeter (dilate a S) ≤ ENNReal.ofReal (a^(n-1)) * perimeter S := by
  refine iSup_le fun ⟨φ,hφ,hc,hb⟩ => ?_
  have h1 : ContDiff ℝ 1 (fun x => φ (a • x)) := hφ.comp (contDiff_const_smul a)
  have h2 : HasCompactSupport (fun x => φ (a • x)) :=
    hc.comp_homeomorph (Homeomorph.smulOfNeZero a ha.ne')
  have he : a • S = dilate a S := Set.ext fun x => mem_smul_set_iff_inv_smul_mem₀ ha.ne' S x
  have hi := Measure.setIntegral_comp_smul_of_pos volume (divergence φ) S ha
  rw [he, finrank_euclideanSpace_fin, smul_eq_mul] at hi
  have hpow : a^(n-1)*a = a^n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have eq : (∫ x in dilate a S, divergence φ x) =
      a^(n-1) * ∫ x in S, divergence (fun x => φ (a • x)) x := by
    simp only [div_scale hφ]
    rw [integral_const_mul, hi, ← mul_assoc, ← mul_assoc, hpow,
      mul_inv_cancel₀ (pow_ne_zero n ha.ne'), one_mul]
  change ENNReal.ofReal (∫ x in dilate a S, divergence φ x) ≤ _
  rw [eq, ENNReal.ofReal_mul (pow_pos ha _).le]
  exact mul_le_mul' le_rfl (le_iSup (fun f : {f : E n → E n //
    ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ ∀ x, ‖f x‖ ≤ 1} =>
    ENNReal.ofReal (∫ x in S, divergence f.val x)) ⟨_,h1,h2,fun x => hb _⟩)

private lemma perimeter_scale (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (S : Set (E n)) :
    perimeter (dilate a S) = ENNReal.ofReal (a^(n-1)) * perimeter S := by
  refine le_antisymm (perimeter_scale_le hn ha S) ?_
  have h := perimeter_scale_le hn (inv_pos.mpr ha) (dilate a S)
  rw [dilate_dilate (inv_pos.mpr ha) ha, inv_mul_cancel₀ ha.ne',
    show dilate 1 S = S by ext; simp [dilate]] at h
  refine (mul_le_mul' (le_refl (ENNReal.ofReal (a^(n-1)))) h).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos ha _).le, ← mul_pow, mul_inv_cancel₀ ha.ne',
    one_pow, ENNReal.ofReal_one, one_mul]
end

variable (d : Dim)

private lemma ball_scale :
    ∃ a : ℝ, 0 < a ∧ a^d.toNat = (rhoStarConst d)⁻¹ ∧
      a^(d.toNat-1) * (d.toNat / unitRadius d.toNat) ≤ area d := by
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  have hr := unitRadius_pos hd
  have hρ := rhoStarConst_pos d
  let a := radius d / unitRadius d.toNat
  have ha : 0 < a := div_pos (radius_pos hρ) hr
  have he : referenceBall d = dilate a (unitBall d.toNat) := by
    have hrad : a * unitRadius d.toNat = radius d := div_mul_cancel₀ _ hr.ne'
    apply Set.ext
    intro x
    simp only [referenceBall, dilate, unitBall, mem_ofPred_eq, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ha).le, inv_mul_lt_iff₀ ha, hrad]
  refine ⟨a,ha,?_,?_⟩
  · rw [← reference_volume hρ, he, measureReal_def, volume_dilate ha,
      volume_unitBall hd, mul_one, ENNReal.toReal_ofReal (pow_pos ha _).le]
  · rw [area, he, perimeter_scale hd ha, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos ha _).le]
    exact mul_le_mul_of_nonneg_left (perimeter_unitBall_ge hd) (pow_pos ha _).le

/-- Approximate the reference ball by tangential polytopes. The dilation
fixes volume exactly, with an arbitrarily small relative area loss. -/
theorem near_ball {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Poly d, P.surface ≤ (1+δ) * area d := by
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  have hr := unitRadius_pos hd
  obtain ⟨a,ha,hpow,harea⟩ := ball_scale d
  obtain ⟨m,ν,hu,hi,hb,hsub,hv⟩ := ball_polytope
    (show 2 ≤ d.toNat by cases d <;> decide) hδ
  let V := volume.real (body ν (unitRadius d.toNat))
  have hV : 1 ≤ V := by
    have hh := measureReal_mono hsub hb.measure_lt_top.ne (μ := volume)
    rw [measureReal_def, volume_unitBall hd, ENNReal.toReal_one] at hh
    exact hh
  have hVp : 0 < V := zero_lt_one.trans_le hV
  let K := V ^ (1 / d.toReal)
  have hK : 1 ≤ K := Real.one_le_rpow hV
    (by cases d <;> norm_num [Dim.toReal])
  have hKp := zero_lt_one.trans_le hK
  have hKpow : K^d.toNat = V := scale_pow hVp.le d
  have hKle : K ≤ 1+δ := by
    have h := pow_le_pow_right₀ hK hd
    rw [pow_one,hKpow] at h
    exact h.trans hv
  have ht : 0 < a/K := div_pos ha hKp
  have hm : volume.real (body ν (a/K * unitRadius d.toNat)) = (rhoStarConst d)⁻¹ := by
    rw [body_volume ht,div_pow,hKpow,div_mul_cancel₀ _ hVp.ne',hpow]
  let P : Poly d := ⟨m,ν,hu,hi,_,mul_pos ht hr,bounded_scale ht hb,hm⟩
  refine ⟨P, ?_⟩
  have he : P.surface = K * (a^(d.toNat-1) * (d.toNat / unitRadius d.toNat)) := by
    change (d.toNat:ℝ) * (a/K * unitRadius d.toNat)⁻¹ * (rhoStarConst d)⁻¹ = _
    rw [← hpow, show a^d.toNat = a^(d.toNat-1)*a by rw [← pow_succ, Nat.sub_add_cancel hd]]
    field_simp
  rw [he]
  exact mul_le_mul hKle harea (by positivity) (by linarith)

end Faces
end RoundDrop
