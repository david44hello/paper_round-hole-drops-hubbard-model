-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupSmooth

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-- Geometric smoothness input. The parameter in H is reciprocal scale.
The normalization of the mean uses physical radii. After changing to
macroscopic radii the test is H(1/L,·), up to the fixed factor δs.

For a mollifier one can seek H by writing the squared cutoff as a
superposition of steps and integrating the mollifier over translated
cubes. A fixed unit cube and the radius as a dilation parameter then
give fixed domains of integration. Only a germ near zero is prescribed. -/
def SmoothProfiles (d : Dim) : Prop :=
  ∃ θ : RoundDrop.Cutoff, ∀ Q : Window d, 0 < Q.s → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
    ∃ (ν : Measure (Space d)) (f : Space d → ℝ),
      IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, SmallShift Q δ y) ∧
      Plateau Q f ∧ Smooth f ∧
      ∀ w : ℝ, 1 ≤ w → ∃ H : ℝ × Space d → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
        (∀ x, H (0,x) = δ*Q.s*f x) ∧
        ∀ᶠ j in atTop, ∀ z x : Space d, meanCut θ Q j z δ w ν x =
          stretch d j * H ((stretch d j)⁻¹, scaledPoint j z x)

variable {H : ℝ × Space d → ℝ} {K : NNReal}

def correction (H : ℝ × Space d → ℝ) (x : Space d) :=
  fderiv ℝ H (0,x) (1,0)

private lemma slice_compact (hc : HasCompactSupport H) (t : ℝ) :
    HasCompactSupport (fun x => H (t,x)) := by
  apply HasCompactSupport.intro (hc.isCompact.image continuous_snd)
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨(t,x),h,rfl⟩)

lemma smooth_correction (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    Smooth (correction H) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ H) := hh.fderiv_right (by simp)
  exact ⟨(hd.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const,
    slice_compact (hc.fderiv_apply ℝ (1,0)) 0⟩

private lemma time_distance (x : Space d) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t,x) - ((0:ℝ),x)‖ = t := by
  simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg ht, ht]

private lemma time_bound (hh : ContDiff ℝ ∞ H) (hK : LipschitzWith K (fderiv ℝ H))
    (x : Space d) {L : ℝ} (hL : 0 < L) :
    |L * (H (L⁻¹,x) - H (0,x)) - correction H x| ≤ (K:ℝ) * L⁻¹ := by
  have hi := inv_pos.mpr hL
  have hd := time_distance x hi.le
  have hb (z : ℝ × Space d) (hz : z ∈ closedBall ((0:ℝ), x) L⁻¹) :
      ‖fderiv ℝ H z - fderiv ℝ H (0,x)‖ ≤ (K:ℝ) * L⁻¹ := by
    rw [← dist_eq_norm]
    exact hK.dist_le_mul_of_le hz
  have h := (convex_closedBall ((0:ℝ),x) L⁻¹).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hh.differentiable (by simp) z) hb (mem_closedBall_self hi.le)
    (show (L⁻¹,x) ∈ closedBall ((0:ℝ),x) L⁻¹ by rw [mem_closedBall,dist_eq_norm,hd])
  rw [hd, show (L⁻¹,x) - ((0:ℝ),x) = L⁻¹ • ((1:ℝ),(0:Space d)) by ext <;> simp,
    map_smul, smul_eq_mul, Real.norm_eq_abs] at h
  have hh' := mul_le_mul_of_nonneg_left h hL.le
  rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL, mul_sub, mul_inv_cancel_left₀ hL.ne'] at hh'
  exact hh'.trans_eq (by field_simp)

def remProfile (H : ℝ × Space d → ℝ) (L : ℝ) (x : Space d) :=
  L * (H (L⁻¹,x) - H (0,x)) - correction H x

lemma smooth_rem (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (L : ℝ) :
    Smooth (remProfile H L) := by
  have hs (t : ℝ) : ContDiff ℝ ∞ (fun x => H (t,x)) :=
    hh.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ha,hb⟩ := smooth_correction hh hc
  have hd := (slice_compact hc L⁻¹).sub (slice_compact hc 0)
  exact ⟨(contDiff_const.mul ((hs L⁻¹).sub (hs 0))).sub ha,
    (HasCompactSupport.mul_left (f := fun _ => L) hd).sub hb⟩

private lemma axis_slice (hh : ContDiff ℝ ∞ H) (x : Space d) (t : ℝ) (a : Fin d.toNat) :
    dAxis a (fun y => H (t,y)) x = fderiv ℝ H (t,x) (0,axis a) := by
  have he := ((hh.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv
  change fderiv ℝ (H ∘ fun y => (t,y)) x (axis a) = _
  rw [he]
  rfl

lemma rem_axis (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (hK : LipschitzWith K (fderiv ℝ H)) {B : NNReal}
    (hB : LipschitzWith B (correction H)) (x : Space d) (a : Fin d.toNat)
    {L : ℝ} (hL : 0 < L) : |dAxis a (remProfile H L) x| ≤ (K:ℝ) + B := by
  have h₁ (t : ℝ) : DifferentiableAt ℝ (fun x => H (t,x)) x :=
    (hh.differentiable (by simp) (t,x)).comp x (by fun_prop)
  have h₂ := (smooth_correction hh hc).1.differentiable (by simp) x
  have hsub : DifferentiableAt ℝ (fun y => H (L⁻¹,y) - H (0,y)) x :=
    (h₁ L⁻¹).sub (h₁ 0)
  have he : dAxis a (remProfile H L) x =
      L * ((fderiv ℝ H (L⁻¹,x) - fderiv ℝ H (0,x)) (0,axis a)) -
        dAxis a (correction H) x := by
    unfold dAxis remProfile
    rw [fderiv_fun_sub (hsub.const_mul L) h₂, fderiv_const_mul hsub,
      fderiv_fun_sub (h₁ L⁻¹) (h₁ 0)]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [← axis_slice hh, ← axis_slice hh]
    rfl
  rw [he]
  apply (abs_sub _ _).trans
  apply add_le_add
  · have ht : ‖fderiv ℝ H (L⁻¹,x) - fderiv ℝ H (0,x)‖ ≤ (K:ℝ)*L⁻¹ := by
      rw [← dist_eq_norm]
      exact hK.dist_le_mul_of_le (by rw [dist_eq_norm,time_distance x (inv_pos.mpr hL).le])
    rw [abs_mul, abs_of_pos hL, ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) hL.le).trans ?_
    rw [show ‖((0:ℝ),axis (d := d) a)‖ = 1 by simp [Prod.norm_def,axis], mul_one]
    exact le_of_eq (by field_simp)
  · rw [← Real.norm_eq_abs]
    apply ((fderiv ℝ (correction H) x).le_opNorm (axis a)).trans
    simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hB

lemma pull_axis {f : Space d → ℝ} (hf : Smooth f) (j : ℕ) (b x : Space d) (a : Fin d.toNat) :
    dAxis a (fun y => f (scaledPoint j b y)) x =
      (stretch d j)⁻¹ * dAxis a f (scaledPoint j b x) := by
  have hp := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const b).const_smul (stretch d j)⁻¹
  have he := ((hf.1.differentiable (by simp) (scaledPoint j b x)).hasFDerivAt.comp x hp).fderiv
  change fderiv ℝ (f ∘ scaledPoint j b) x (axis a) = _
  rw [show fderiv ℝ (f ∘ scaledPoint j b) x = _ from he]
  simp [dAxis, scaledPoint]


/-- Recover the required quantitative error estimates from a single
smooth path. In particular the initial test is independent of w. -/
theorem expansion_of_paths (h : SmoothProfiles d) : ProfileExpansion d := by
  obtain ⟨θ,hθ⟩ := h
  refine ⟨θ,?_⟩
  intro Q hs δ hδ hd
  obtain ⟨ν,f,hν,hy,hp,hf,hH⟩ := hθ Q hs δ hδ hd
  refine ⟨ν,f,hν,hy,hp,hf,?_⟩
  intro w hw
  obtain ⟨H,hh,hc,hzero,hmean⟩ := hH w hw
  have hψ := smooth_correction hh hc
  refine ⟨correction H,hψ,?_⟩
  intro ε he
  have hd' : ContDiff ℝ ∞ (fderiv ℝ H) := hh.fderiv_right (by simp)
  obtain ⟨K,hK⟩ := hd'.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) (by simp)
  obtain ⟨B,hB⟩ := hψ.1.lipschitzWith_of_hasCompactSupport hψ.2 (by simp)
  have ht : Tendsto (fun j => ((K:ℝ) + B) / stretch d j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (stretch_large d)
  filter_upwards [hmean, ht.eventually_lt_const he, eventually_ge_atTop 1] with j hm hj hj'
  intro z
  have hL := stretch_pos d hj'
  have hr := smooth_rem hh hc (stretch d j)
  refine ⟨fun x => remProfile H (stretch d j) (scaledPoint j z x), hr.pull hj' z, ?_, ?_⟩
  · intro x
    rw [div_eq_mul_inv] at hj
    constructor
    · exact (time_bound hh hK _ hL).trans
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right B.coe_nonneg)
          (inv_nonneg.mpr hL.le)).trans hj.le)
    · intro a
      rw [pull_axis hr, abs_mul, abs_of_pos (inv_pos.mpr hL), mul_comm]
      exact (mul_le_mul_of_nonneg_right (rem_axis hh hc hK hB _ _ hL)
        (inv_nonneg.mpr hL.le)).trans hj.le
  · funext x
    simp only [hm, remProfile, hzero]
    ring

theorem smoothing_of_paths {c C : ℝ} (hb : Size.Bounds d c C) (hex : Extraction d)
    (h : SmoothProfiles d) : Smoothing d :=
  smoothing_of_expansion hb hex (expansion_of_paths h)

end RoundDrop.Blowup
