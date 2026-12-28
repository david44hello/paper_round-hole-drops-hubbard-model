-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Geometry

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {k : ℕ} {δ : ℝ}

def bumpSlope (b : Space d → ℝ) (s : Space d) :=
  ∑ a : Fin d.toNat, (fderiv ℝ b s (axis (d := d) a))^2

/-- One scalar cutoff. Retaining its unnormalized mass M is useful
when estimating the loss from a spinor that is close to constant. -/
structure Bump (B : Set (Space d)) (δ M : ℝ) (b : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  small : ∀ s, |b s| ≤ 1
  inside : Function.support b ⊆ B
  mass : (∫ s, (b s)^2) = M
  slow : (∫ s, bumpSlope b s) ≤ δ*M

lemma scale_integral (f : Space d → ℝ) {a : ℝ} (ha : 0 < a) (y : Space d) :
    (∫ x, f (a • (x-y))) = (a ^ d.toNat)⁻¹ * ∫ x, f x := by
  rw [integral_sub_right_eq_self (fun x => f (a • x)) y,
    Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le),
    finrank_euclideanSpace_fin,smul_eq_mul]

lemma scale_slope {b : Space d → ℝ} (hb : ContDiff ℝ ∞ b) (a : ℝ) (y x : Space d) :
    bumpSlope (fun s => b (a • (s-y))) x = a^2 * bumpSlope b (a • (x-y)) := by
  let L : Space d →L[ℝ] Space d := a • ContinuousLinearMap.id ℝ _
  have ht : HasFDerivAt (fun s => a • (s-y)) L x := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul a
  have h := ((hb.differentiable (by simp) _).hasFDerivAt.comp x ht).fderiv
  unfold bumpSlope
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (fderiv ℝ (b ∘ fun s => a • (s-y)) x (axis i))^2 = _
  rw [h]
  simp [L,mul_pow]

lemma wide_bump (d : Dim) (hδ : 0 < δ) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ y : Space d,
      ∃ b, Bump (Metric.ball y R) δ M b := by
  let b : ContDiffBump (0 : Space d) := ⟨1,2,one_pos,by norm_num⟩
  let m := ∫ x, (b x)^2
  let e := ∫ x, bumpSlope b x
  have hm : 0 < m := by
    refine (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (b.hasCompactSupport.comp_left (g := fun t : ℝ => t^2) (by simp))
      (fun _ => sq_nonneg _) (x := 0) ?_
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),one_pow]
    exact one_ne_zero
  have hc : ContinuousAt (fun a : ℝ => a^2 * e) 0 := by fun_prop
  have he : ∀ᶠ a : ℝ in 𝓝 0, a^2 * e < δ * m := hc.eventually
    (gt_mem_nhds (by simpa using mul_pos hδ hm))
  obtain ⟨a,ha,h⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨2/a,(a^d.toNat)⁻¹ * m,by positivity,by positivity,fun y => ?_⟩
  let f := fun x => b (a • (x-y))
  have hs : Function.support f ⊆ Metric.ball y (2/a) := by
    intro x hx
    rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀' ha]
    have h' : a • (x-y) ∈ Metric.ball (0 : Space d) b.rOut := by
      rw [← b.support_eq]
      exact hx
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at h'
    exact h'
  have hs' : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall y (2/a))
    fun x hx => Classical.byContradiction fun hn => hx (Metric.ball_subset_closedBall (hs hn))
  have hm' : ContDiff ℝ ∞ (fun x : Space d => a • (x-y)) := by fun_prop
  refine ⟨f,b.contDiff.comp hm',
    hs',fun x => ?_,hs,scale_integral (fun x => (b x)^2) ha y,?_⟩
  · exact (abs_of_nonneg b.nonneg).trans_le b.le_one
  · simp only [f,scale_slope b.contDiff]
    rw [integral_const_mul,scale_integral (bumpSlope b) ha y]
    have h' := mul_le_mul_of_nonneg_left h.le (show 0 ≤ (a^d.toNat)⁻¹ by positivity)
    change a^2 * ((a^d.toNat)⁻¹ * e) ≤ _
    linarith only [h']

/-- Any fixed number of separated translates fits into one large ball. -/
lemma separated (d : Dim) (k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ W : ℝ, 0 < W ∧ ∀ y : Space d, ∃ x : Fin k → Space d,
      (∀ i, Metric.ball (x i) R ⊆ Metric.ball y W) ∧
      Pairwise fun i l => Disjoint (Metric.ball (x i) R) (Metric.ball (x l) R) := by
  refine ⟨R+2*R*k,by positivity,fun y => ?_⟩
  let e := axis (d := d) (firstAxis d)
  have he : ‖e‖ = 1 := by simp [e,axis]
  let x (i : Fin k) := y + (2*R*(i.val:ℝ)) • e
  refine ⟨x,fun i z hz => ?_,fun i l hil => Metric.ball_disjoint_ball ?_⟩
  · have h : dist (x i) y ≤ 2*R*k := by
      rw [dist_eq_norm,show x i - y = (2*R*(i.val:ℝ)) • e by simp [x],norm_smul,he,
        mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) (by positivity)
    exact (dist_triangle z (x i) y).trans_lt (add_lt_add_of_lt_of_le hz h)
  · rw [dist_eq_norm,show x i - x l = (2*R*((i.val:ℝ)-l.val)) • e by
      rw [mul_sub,sub_smul]; simp [x],norm_smul,he,mul_one,Real.norm_eq_abs,
      abs_mul,abs_of_pos (by positivity : 0 < 2*R)]
    have hh : (1:ℝ) ≤ |(i.val:ℝ) - l.val| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hil) with h|h
      · have hi : (i.val:ℝ) + 1 ≤ l.val := by exact_mod_cast h
        exact le_trans (by linarith : (1:ℝ) ≤ -((i.val:ℝ) - l.val)) (neg_le_abs _)
      · have hi : (l.val:ℝ) + 1 ≤ i.val := by exact_mod_cast h
        exact le_trans (by linarith : (1:ℝ) ≤ (i.val:ℝ) - l.val) (le_abs_self _)
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*R)]

end RoundDrop.SpectralWindow
