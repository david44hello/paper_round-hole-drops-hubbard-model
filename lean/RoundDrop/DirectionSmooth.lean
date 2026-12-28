-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.DirectionAverage

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped Convolution
open Metric
namespace Average
variable {d : Dim} {u : Orbitals d} {g : Space d → Direction}

def bump (d : Dim) : ContDiffBump (0 : Space d) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

def ker (d : Dim) := (bump d).normed volume

def link : Direction →L[ℝ] ℝ →L[ℝ] Direction :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip

def smooth (g : Space d → Direction) := g ⋆[link,volume] ker d

lemma smooth_apply (g : Space d → Direction) (x : Space d) :
    smooth g x = ∫ t, ker d (x-t) • g t := rfl

lemma regular (d : Dim) : ContDiff ℝ ∞ (ker d) ∧ HasCompactSupport (ker d) :=
  ⟨(bump d).contDiff_normed,(bump d).hasCompactSupport_normed⟩

lemma ker_int (x : Space d) : Integrable (fun y => ker d (x-y)) volume :=
  (Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable (bump d).integrable_normed

lemma ker_mass (x : Space d) : (∫ t, ker d (x-t)) = 1 := by
  rw [integral_sub_left_eq_self (ker d) volume x]
  exact (bump d).integral_normed

lemma ker_local (x t : Space d) (ht : t ∉ ball x 1) : x-t ∉ tsupport (ker d) := by
  rw [ker,ContDiffBump.tsupport_normed_eq,mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm]
  change ¬ dist t x ≤ 1/2
  rw [mem_ball] at ht
  linarith

lemma differentiable (hg : LocallyIntegrable g volume) (x : Space d) :
    DifferentiableAt ℝ (smooth g) x :=
  ((regular d).2.hasFDerivAt_convolution_right link hg ((regular d).1.of_le (by simp)) x).differentiableAt

lemma derivative (hg : LocallyIntegrable g volume) (x v : Space d) :
    fderiv ℝ (smooth g) x v = ∫ t, fderiv ℝ (ker d) (x-t) v • g t := by
  have hd := (regular d).2.hasFDerivAt_convolution_right link hg ((regular d).1.of_le (by simp)) x
  unfold smooth
  rw [hd.fderiv,convolution_precompR_apply _ hg ((regular d).2.fderiv ℝ)
    ((regular d).1.continuous_fderiv (by simp))]
  rfl

lemma centered (hg : LocallyIntegrable g volume) (p : Direction) :
    smooth (fun t => g t - p) = fun y => smooth g y - p := by
  funext x
  have hi : Integrable (fun t => ker d (x-t) • g t) volume :=
    (regular d).2.convolutionExists_right link hg (regular d).1.continuous x
  rw [smooth_apply,smooth_apply]
  simp_rw [smul_sub]
  rw [integral_sub hi ((ker_int x).smul_const p), integral_smul_const,ker_mass,one_smul]

lemma smooth_norm (h : u.IsState) (x : Space d) : ‖smooth u.magnet x‖ ≤ 1 := by
  rw [smooth_apply,← ker_mass x]
  apply norm_integral_le_of_norm_le (ker_int x)
  filter_upwards [h.unit] with t ht
  have hn : ‖u.magnet t‖ ≤ 1 := by
    by_cases hp : t ∈ u.occupied
    · simp [Orbitals.magnet,hp,ht hp]
    simp [Orbitals.magnet,hp]
  have hv : 0 ≤ ker d (x-t) := (bump d).nonneg_normed _
  rw [norm_smul,Real.norm_of_nonneg hv]
  exact mul_le_of_le_one_right hv hn

lemma exists_caps (d : Dim) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ (∀ x, ‖ker d x‖ ≤ B) ∧
      ∀ x, ‖fderiv ℝ (ker d) x‖ ≤ D := by
  obtain ⟨B,hB⟩ := (regular d).1.continuous.norm.bddAbove_range_of_hasCompactSupport (regular d).2.norm
  obtain ⟨D,hD⟩ := ((regular d).1.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    ((regular d).2.fderiv ℝ).norm
  exact ⟨max 1 B,max 1 D,lt_of_lt_of_le one_pos (le_max_left _ _),
    lt_of_lt_of_le one_pos (le_max_left _ _),fun x => (hB ⟨x,rfl⟩).trans (le_max_right _ _),
    fun x => (hD ⟨x,rfl⟩).trans (le_max_right _ _)⟩

lemma deviation (h : u.IsState) {B : ℝ} (hB : ∀ x, ‖ker d x‖ ≤ B) (x : Space d) :
    ‖smooth u.magnet x - u.magnet x‖ ≤ B * average u x := by
  rw [← show smooth (fun t => u.magnet t - u.magnet x) x = _ from
    congrFun (centered (h.magnet_bound.locallyIntegrable one_le_two) (u.magnet x)) x,smooth_apply]
  exact average_bound h x (fun t => hB _) fun t ht =>
    image_eq_zero_of_notMem_tsupport (ker_local x t ht)

lemma grad_bound (h : u.IsState) {D : ℝ} (hD : 0 < D)
    (hd : ∀ x, ‖fderiv ℝ (ker d) x‖ ≤ D) (x : Space d) :
    ‖fderiv ℝ (smooth u.magnet) x‖ ≤ D * average u x := by
  have hl := h.magnet_bound.locallyIntegrable one_le_two
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD.le (avg_nonneg u x)) fun v => ?_
  have he : fderiv ℝ (smooth (fun t => u.magnet t - u.magnet x)) x =
      fderiv ℝ (smooth u.magnet) x := by
    rw [centered hl]
    exact ((differentiable hl x).hasFDerivAt.sub_const _).fderiv
  have hp : LocallyIntegrable (fun t : Space d => u.magnet x) volume :=
    continuous_const.locallyIntegrable
  rw [← he, derivative (g := fun t => u.magnet t - u.magnet x) (hl.sub hp),mul_right_comm]
  refine average_bound h x (b := fun t => fderiv ℝ (ker d) (x-t) v)
    (fun t => ((fderiv ℝ (ker d) (x-t)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))) ?_
  intro t ht
  rw [fderiv_of_notMem_tsupport ℝ (ker_local _ _ ht),zero_apply]

end Average

end RoundDrop
