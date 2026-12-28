-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FlatCount
public import RoundDrop.Bulk
import all RoundDrop.FacesBall

@[expose] public section
noncomputable section
namespace RoundDrop.Flat

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1 OptimalBalls
variable {d : Dim}

lemma scaled_power (d : Dim) {t : ℝ} (ht : 0 < t) :
    (t^d.toNat) ^ power d = t^(d.toNat-1) := by
  rw [← Real.rpow_natCast_mul ht.le,← Real.rpow_natCast]
  congr 1
  cases d <;> norm_num [power,Dim.toReal,Dim.toNat]

lemma to_top (j : ℝ → ℕ)
    (hj : Tendsto (fun t : ℝ => (j t:ℝ) / t^d.toNat) atTop (𝓝 (rhoStarConst d))) :
    Tendsto j atTop atTop := by
  have ht := Tendsto.pos_mul_atTop (rhoStarConst_pos d) hj
    (tendsto_pow_atTop (by cases d <;> decide : d.toNat ≠ 0))
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact div_mul_cancel₀ _ (pow_pos ht d.toNat).ne'

lemma normalized_limit (hen : TwoTerms d) (j : ℝ → ℕ)
    (hj : Tendsto (fun t : ℝ => (j t:ℝ)/t^d.toNat) atTop (𝓝 (rhoStarConst d))) :
    Tendsto (fun t : ℝ => (energyAt d (j t) - kappaConst d * j t) / t^(d.toNat-1)) atTop
      (𝓝 (surfaceTerm d * (rhoStarConst d)^power d)) := by
  have htop := to_top j hj
  have hc : ContinuousAt (fun x : ℝ => x ^ power d) (rhoStarConst d) :=
    continuousAt_id.rpow_const (Or.inr (power_pos d).le)
  have he : Tendsto (normalized d) atTop (𝓝 (surfaceTerm d)) := hen
  refine ((he.comp htop).mul (hc.tendsto.comp hj)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),htop.eventually (eventually_ge_atTop 1)]
    with t ht ha
  simp only [Function.comp_apply, normalized,Real.div_rpow (Nat.cast_nonneg _) (pow_pos ht _).le,
    scaled_power d ht]
  change _ / surfaceScale d (j t) * (surfaceScale d (j t) / _) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ (scale_pos d ha).ne']

lemma form_bound (hen : TwoTerms d) (hb : Bulk d) (he : Expansion d) (h : Trial d) :
    surfaceTerm d * (rhoStarConst d)^power d ≤ surface d := by
  choose! j h₁ h₂ using h
  have hc := count hb he j h₂
  refine le_of_tendsto_of_tendsto (normalized_limit hen j hc) he.2 ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact div_le_div_of_nonneg_right (h₁ t ht) (pow_pos ht _).le

lemma positive_area (d : Dim) :
    (d.toNat:ℝ)/unitRadius d.toNat ≤ area d * (rhoStarConst d)^power d := by
  obtain ⟨a,ha,he,hl⟩ := Faces.ball_scale d
  have hρ := rhoStarConst_pos d
  have hm : a^(d.toNat-1) * (rhoStarConst d)^power d = 1 := by
    rw [← scaled_power d ha, he, ← Real.mul_rpow (inv_pos.mpr hρ).le hρ.le,
      inv_mul_cancel₀ hρ.ne',Real.one_rpow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
  rw [mul_right_comm,hm,one_mul]

lemma upper (hen : TwoTerms d) (hb : Bulk d) (he : Expansion d) (h : Trial d) :
    sigma d ≤ coeff d := by
  have hd : 0 < (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  have ht : 0 < (d.toNat : ℝ)/unitRadius d.toNat :=
    div_pos hd (unitRadius_pos (by cases d <;> decide))
  have hv : 0 ≤ coeff d :=
    mul_nonneg (mul_nonneg (by norm_num) (weylConst_nonneg _)) (Real.rpow_nonneg (kappaConst_pos d).le _)
  apply le_of_mul_le_mul_right _ (ht.trans_le (positive_area d))
  rw [← mul_assoc]
  exact (form_bound hen hb he h).trans (mul_le_mul_of_nonneg_left (positive_area d) hv)

end RoundDrop.Flat
