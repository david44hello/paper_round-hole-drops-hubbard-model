-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Dirichlet
public import OptimalBalls.Scaling
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace RoundDrop.Flat

open HubbardCoexistence HubbardFerro OptimalBalls Filter Topology

/-- Dilation of the ball moves the cutoff to `θ * t²` in the unit-volume problem. -/
theorem riesz_dilate (d : Dim) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Riesz d t θ = rieszMean 1 (unitBall d.toNat) (θ * t^2) / t^2 := by
  simp only [Riesz, rieszMean_eq_tsum, Real.rpow_one]
  rw [div_eq_inv_mul, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [eigenvalue_dilate ht, inv_pow, mul_max_of_nonneg _ _ (inv_nonneg.mpr (sq_nonneg t)),
    mul_zero, mul_sub, mul_comm θ, inv_mul_cancel_left₀ (pow_ne_zero 2 ht.ne')]

private lemma weyl_pow {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) (n : ℕ) :
    (θ * t^2) ^ (1 + (n : ℝ)/2) = θ ^ (1 + (n : ℝ)/2) * (t^2 * t^n) := by
  rw [Real.mul_rpow hθ.le (sq_nonneg t), ← Real.rpow_natCast_mul ht.le,
    show ((2 : ℕ) : ℝ) * (1 + (n : ℝ)/2) = 2 + (n : ℝ) by push_cast; ring,
    Real.rpow_add ht, Real.rpow_two, Real.rpow_natCast]

/-- The volume term minus the Riesz mean, per unit of surface scale, at any fixed
positive cutoff. Frank–Larson is applied at energy `θ * t²`. -/
theorem riesz_deficit (d : Dim) (hf : FrankLarsonBall 1 d.toNat) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t : ℝ => (lead d θ * t^d.toNat - Riesz d t θ) / t^(d.toNat-1))
      atTop (𝓝 (1/4 * weylConst 1 (d.toNat-1) * θ^(1+((d.toNat:ℝ)-1)/2) *
        ((d.toNat:ℝ) / unitRadius d.toNat))) := by
  have htop : Tendsto (fun t : ℝ => θ * t^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop hθ
  unfold FrankLarsonBall at hf
  have h := ((hf.tendsto_div_nhds_zero.comp htop).mul_const
    (θ^(1+((d.toNat:ℝ)-1)/2))).const_sub
      (1/4 * weylConst 1 (d.toNat-1) * θ^(1+((d.toNat:ℝ)-1)/2) *
        ((d.toNat:ℝ) / unitRadius d.toNat))
  rw [zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs := weyl_pow hθ ht (d.toNat-1)
  rw [Nat.cast_sub (show 1 ≤ d.toNat by cases d <;> decide), Nat.cast_one] at hs
  simp only [Function.comp_apply, lead, riesz_dilate d ht, weyl_pow hθ ht d.toNat, hs]
  field_simp
  ring

/-- The two ball limits used for the Dirichlet bound in Remark 4.2. -/
theorem expansion (d : Dim) (hb : Bulk d) (hf : OptimalBalls.FrankLarsonBall 1 d.toNat) :
    Expansion d := by
  constructor
  · intro θ hθ
    have h := ((riesz_deficit d hf hθ).div_atTop tendsto_id).const_sub (lead d θ)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [id_eq, div_div, pow_sub_one_mul (show d.toNat ≠ 0 by cases d <;> decide),
      sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne'), sub_sub_cancel]
  · have h := riesz_deficit d hf (HubbardSurface.Sec1.kappaConst_pos d)
    rw [hb.1] at h
    have hsmall : Tendsto (fun t : ℝ => 1 / t^(d.toNat-1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by cases d <;> decide))
    simpa only [add_div, add_zero, surface, coeff] using h.add hsmall

end RoundDrop.Flat
