-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.AlignedMaskBlend

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

namespace AlignedMask
variable {K : NNReal} {θ : Cutoff} {w : ℝ}
  {u : Orbitals d} {x : Space d} {m : Space d → Direction}

/-- Increments on the occupied line see the derivative of the cutoff
only through the discrepancy between the two directions. -/
lemma increment_bound (hK : LipschitzWith K θ.θ) (Q : Window d) (hw : 1 ≤ w)
    (m : Space d → Direction) (hx : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (y : Space d) (v : Spinor) :
    ‖(make θ Q w m y - make θ Q w m x) (localLine u x v)‖ ≤
      (2*‖m y-m x‖ + K * dist y x * (2*‖m x-u.magnet x‖)) * ‖v‖ := by
  rw [sub_apply]
  refine (blend_gap (gate_range θ Q w y) (gate θ Q w x) (m y) (m x)
    (localLine u x v)).trans ?_
  have hgate : |gate θ Q w y - gate θ Q w x| ≤ K * dist y x := by
    rw [← Real.dist_eq]
    exact (gate_lip hK Q hw).dist_le_mul _ _
  have hl := old_contract hx v
  have he := (mismatch hx (m x) _ (old_fixes hx v)).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [add_mul,mul_assoc (K * dist y x)]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
    (mul_le_mul hgate he (norm_nonneg _) (by positivity))

/-- Use difference quotients on an axis to avoid differentiating the
radial saturation at its threshold. The test spinor is held fixed. -/
lemma axis_speed (hK : LipschitzWith K θ.θ) (Q : Window d) (hw : 1 ≤ w)
    (hm : DifferentiableAt ℝ m x) (hM : DifferentiableAt ℝ (make θ Q w m) x)
    (hx : x ∈ u.occupied → ‖u.spin x‖ = 1) (i : Fin d.toNat) :
    ‖(diff (make θ Q w m) i x).comp (localLine u x)‖ ≤
      2*‖fderiv ℝ m x‖ + K*(2*‖m x-u.magnet x‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let e : Space d := axis i
  let M := make θ Q w m
  let D := fun t : ℝ => t⁻¹ • (M (x+t • e) - M x)
  let dm := fun t : ℝ => t⁻¹ • (m (x+t • e) - m x)
  let a := ‖m x-u.magnet x‖
  have h₁ : Tendsto D (𝓝[>] 0) (𝓝 (diff M i x)) :=
    (hM.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right
  have h₂ : Tendsto dm (𝓝[>] 0) (𝓝 (fderiv ℝ m x e)) :=
    (hm.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right
  have htest : Continuous (fun A : Line => ‖A (localLine u x v)‖) :=
    (continuous_id.clm_apply continuous_const).norm
  have hL := (htest.tendsto _).comp h₁
  have hR := (((h₂.norm.const_mul 2).add_const (K * (2*a))).mul_const ‖v‖)
  have he : ‖e‖ = 1 := by simp [e,axis]
  have hu : ‖fderiv ℝ m x e‖ ≤ ‖fderiv ℝ m x‖ :=
    ((fderiv ℝ m x).le_opNorm _).trans_eq (by rw [he,mul_one])
  refine le_trans (le_of_tendsto_of_tendsto hL hR ?_)
    (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num :
      (0:ℝ) ≤ 2)) le_rfl) (norm_nonneg v))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change ‖(t⁻¹ • (M (x + t • e) - M x)) (localLine u x v)‖ ≤
    (2 * ‖t⁻¹ • (m (x + t • e) - m x)‖ + K * (2*a)) * ‖v‖
  rw [smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  refine (mul_le_mul_of_nonneg_left (increment_bound hK Q hw m hx (x+t • e) v)
    (inv_pos.mpr ht).le).trans_eq ?_
  rw [dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,he,mul_one]
  unfold a
  field_simp

/-- The multiplier may be chosen before the window and the state. -/
def speedFactor (d : Dim) (K : NNReal) : ℝ := d.toNat * (8*(1+(K:ℝ)^2))

lemma speedFactor_nonneg (d : Dim) (K : NNReal) : 0 ≤ speedFactor d K := by
  unfold speedFactor
  positivity

lemma total_speed (hK : LipschitzWith K θ.θ) (Q : Window d) (hw : 1 ≤ w)
    (hm : DifferentiableAt ℝ m x) (hM : DifferentiableAt ℝ (make θ Q w m) x)
    (hx : x ∈ u.occupied → ‖u.spin x‖ = 1) :
    speedSq (make θ Q w m) x (localLine u x) ≤
      speedFactor d K * (‖m x-u.magnet x‖^2 + ‖fderiv ℝ m x‖^2) := by
  let a := ‖m x-u.magnet x‖
  let b := ‖fderiv ℝ m x‖
  have h : (2*b + K*(2*a))^2 ≤ 8*(1+(K:ℝ)^2)*(a^2+b^2) := by
    linarith only [sq_nonneg (b-K*a),sq_nonneg a,mul_nonneg (sq_nonneg (K:ℝ)) (sq_nonneg b)]
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (axis_speed hK Q hw hm hM hx i) 2).trans h) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,speedFactor,
    ← mul_assoc (d.toNat:ℝ)]

end AlignedMask
end RoundDrop.Splice
