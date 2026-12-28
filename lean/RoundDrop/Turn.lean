-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TurnPath

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Splice SpinFrame
namespace Turning
variable {d : Dim} {w : ℝ} {p : Direction} {Q : Window d} {x : Space d}
  {f : Space d → Direction} {u : Orbitals d} {D : ℝ}

lemma rotate_lip (Q : Window d) (hw : 0 < w) (hp : ‖p‖ = 1)
    {K : NNReal} (hf : LipschitzWith K f) :
    LipschitzWith ⟨8/w + 16*w*K,by positivity⟩ (rotate Q w p f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  refine (rotate_diff Q hw hp f x y).trans ?_
  change _ ≤ (8/w + 16*w*(K:ℝ)) * dist x y
  rw [add_mul,mul_assoc (16*w),← dist_eq_norm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (by positivity))

/-- Take the two parts of the difference estimate to the limit together.
The first term pays only for the change in depth. -/
lemma axis_bound (hw : 0 < w) (hp : ‖p‖ = 1) (hf : DifferentiableAt ℝ f x)
    (hr : DifferentiableAt ℝ (rotate Q w p f) x) (i : Fin d.toNat) :
    ‖fderiv ℝ (rotate Q w p f) x (axis i)‖ ≤ 8/w + 16*w*‖fderiv ℝ f x‖ := by
  let r := rotate Q w p f
  let e : Space d := axis i
  have he : ‖e‖ = 1 := by simp [e,axis]
  have h₁ : Tendsto (fun t : ℝ => t⁻¹ • (r (x+t • e)-r x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ r x e)) :=
    (hr.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right
  have h₂ : Tendsto (fun t : ℝ => t⁻¹ • (f (x+t • e)-f x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x e)) :=
    (hf.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right
  have hle : ‖fderiv ℝ f x e‖ ≤ ‖fderiv ℝ f x‖ :=
    ((fderiv ℝ f x).le_opNorm _).trans_eq (by rw [he,mul_one])
  refine le_trans (le_of_tendsto_of_tendsto h₁.norm
    ((h₂.norm.const_mul (16*w)).const_add (8/w)) ?_)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity)))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change ‖t⁻¹ • (r (x+t • e)-r x)‖ ≤ 8/w + 16*w*‖t⁻¹ • (f (x+t • e)-f x)‖
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le]
  refine (mul_le_mul_of_nonneg_left (rotate_diff Q hw hp f (x+t • e) x)
    (inv_pos.mpr ht).le).trans_eq ?_
  rw [dist_self_add_left,norm_smul,Real.norm_of_nonneg ht.le,he,mul_one]
  field_simp

lemma energy_bound (hw : 0 < w) (hp : ‖p‖ = 1) (hf : DifferentiableAt ℝ f x)
    (hr : DifferentiableAt ℝ (rotate Q w p f) x)
    (hx : ‖f x - u.magnet x‖^2 + ‖fderiv ℝ f x‖^2 ≤ D*u.D₃ x) :
    gradSq (rotate Q w p f) x ≤ 384/w^2 + (1536*w^2*D)*u.D₃ x := by
  have hd : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hl : ‖fderiv ℝ f x‖^2 ≤ D*u.D₃ x :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans hx
  calc
    _ ≤ ∑ _i : Fin d.toNat, (8/w + 16*w*‖fderiv ℝ f x‖)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (axis_bound hw hp hf hr i) 2
    _ = (d.toNat:ℝ) * (8/w + 16*w*‖fderiv ℝ f x‖)^2 := by simp
    _ ≤ 3 * (8/w + 16*w*‖fderiv ℝ f x‖)^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ ≤ 384/w^2 + (1536*w^2)*‖fderiv ℝ f x‖^2 := by
      rw [show 384/w^2 = 6*(8/w)^2 by ring]
      linarith only [sq_nonneg (8/w - 16*w*‖fderiv ℝ f x‖)]
    _ ≤ _ := by
      rw [mul_assoc (1536*w^2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity))

end Turning

open Turning

/-- A phase-compatible interpolation with a uniform layer cost. -/
theorem turn (d : Dim) : Splice.Turn d := by
  intro D hD
  refine ⟨384,by norm_num,?_⟩
  intro w hw
  have hw' : 0 < w := zero_lt_one.trans_le hw
  refine ⟨1536*w^2*D,by positivity,?_⟩
  rintro Q u f p _ ⟨⟨K,hK⟩,hb,ha⟩ hp
  have hr := rotate_lip Q hw' hp hK
  refine ⟨rotate Q w p f,⟨_,hr⟩,fun _ => clip_le (by norm_num : (0:ℝ)<1/2) _,
    fun _ => rotate_out hw' hp,fun _ => rotate_in hw',
    fun x => rotate_unit Q hw' hp (hb x),?_⟩
  filter_upwards [ha,hK.ae_differentiableAt,hr.ae_differentiableAt] with x hx hf hrot
  exact fun _ => energy_bound hw' hp hf hrot hx

end RoundDrop
