-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.MollifiedTransition

@[expose] public section
noncomputable section
namespace RoundDrop.Mollified

open RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-- A single formula through and beyond width zero. Both integration
domains are fixed, and the extension need not be positive at negative
width. -/
def formula (θ : RoundDrop.Cutoff) (Q : Window d) (δ : ℝ)
    (f : ContDiffBump (0 : Space d)) (p : ℝ × Space d) :=
  ∫ t in radii Q.s δ 1, ∫ v in Set.Ioo (1:ℝ) 2,
    weight θ v * mass Q f (t-p.1*v,p.2)

theorem smooth_formula (θ : RoundDrop.Cutoff) (Q : Window d) (δ : ℝ)
    (f : ContDiffBump (0 : Space d)) :
    ContDiff ℝ ∞ (formula θ Q δ f) := by
  let G (z : (ℝ × Space d) × ℝ) (v : ℝ) := weight θ v * mass Q f (z.2-z.1.1*v,z.1.2)
  have hG : ContDiff ℝ ∞ (Function.uncurry G) := by
    apply ContDiff.mul ((weight_smooth θ).comp contDiff_snd)
    exact (smooth_mass Q f).comp
      (show ContDiff ℝ ∞ (fun z : ((ℝ × Space d) × ℝ) × ℝ =>
        (z.1.2 - z.1.1.1*z.2,z.1.1.2)) by fun_prop)
  have h : ContDiff ℝ ∞ (fun z => ∫ v in Set.Ioo (1:ℝ) 2, G z v) :=
    smooth_integral isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self hG
  exact smooth_integral (F := fun p t => ∫ v in Set.Ioo (1:ℝ) 2, G (p,t) v)
    isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self h

variable {Q : Window d} {δ u : ℝ}

private lemma swap (θ : RoundDrop.Cutoff) (Q : Window d) (δ u : ℝ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (x : Space d) :
    macroscopic θ Q δ ν u x =
      ∫ t in radii Q.s δ 1, ∫ y, step θ ((t - rad Q (x-y)) / u) ∂ν := by
  let ρ := (volume : Measure ℝ).restrict (radii Q.s δ 1)
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr
    (by unfold radii; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let g (y : Space d) (t : ℝ) := step θ ((t - rad Q (x-y)) / u)
  have hc : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    have h := (rad_lip Q).continuous
    have hs := (step_smooth θ).continuous
    fun_prop
  have hi : Integrable (Function.uncurry g) (ν.prod ρ) := by
    apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    filter_upwards with z
    unfold Function.uncurry g step
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (θ.range _).1 (θ.range _).2
  exact integral_integral_swap hi

lemma formula_eq (θ : RoundDrop.Cutoff) (f : ContDiffBump (0 : Space d))
    (hu : 0 < u) (ht : 2*u < start Q.s δ 1) (x : Space d) :
    macroscopic θ Q δ (shiftLaw f) u x = formula θ Q δ f (u,x) := by
  rw [swap]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hm
  exact center_integral θ Q f x t hu (ht.trans hm.1)

lemma macroscopic_off (θ : RoundDrop.Cutoff) (hs : 0 < Q.s) (hd : δ ≤ 1/8)
    (hδ : 0 < δ) (hu : 0 < u) (ν : Measure (Space d))
    (hy : ∀ᵐ y ∂ν, SmallShift Q δ y) {x : Space d} (hx : x ∉ box Q) :
    macroscopic θ Q δ ν u x = 0 := by
  unfold macroscopic
  apply integral_eq_zero_of_ae
  filter_upwards [hy] with y h
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hr : t ≤ rad Q (x-y) := by
    by_contra! hlt
    apply hx
    intro i
    have h₁ : t < (1-δ)*Q.s := by simpa only [stop, mul_one] using ht.2
    have he : Q.coord (x-y) = Q.coord x - Q.U.symm y := by
      rw [Window.coord, Window.coord, ← map_sub, sub_right_comm]
    have h₂ := (coord_le_rad Q (x-y) i).trans_lt (hlt.trans h₁)
    rw [he, PiLp.sub_apply] at h₂
    have ha := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) hs.le
    linarith [abs_sub_abs_le_abs_sub (Q.coord x i) (Q.U.symm y i), h i]
  have hz : (t - rad Q (x-y))/u ≤ 1 :=
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hu.le).trans zero_le_one
  simp only [θ.before _ hz, sq, mul_zero, Pi.zero_apply]

/-- The zero-width extension for the actual radial mollifier and
the complementary transition of Proposition 5.2. -/
theorem extension (d : Dim) : Blowup.Extension d := by
  intro Q δ hs hδ hd
  let f := kernelBump Q δ hs hδ
  let B : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,one_lt_two⟩
  let A : ContDiffBump Q.z := ⟨4*Q.s,4*Q.s+1,by positivity,lt_add_one _⟩
  let H (p : ℝ × Space d) := B p.1 * A p.2 * formula transition Q δ f p
  refine ⟨H, ((B.contDiff.comp contDiff_fst).mul (A.contDiff.comp contDiff_snd)).mul
    (smooth_formula transition Q δ f), ?_, ?_⟩
  · apply HasCompactSupport.intro (B.hasCompactSupport.isCompact.prod A.hasCompactSupport.isCompact)
    intro p hp
    by_cases hb : p.1 ∈ tsupport B
    · have ha : p.2 ∉ tsupport A := fun ha => hp ⟨hb,ha⟩
      simp [H, image_eq_zero_of_notMem_tsupport ha]
    simp [H, image_eq_zero_of_notMem_tsupport hb]
  have hs' : 0 < start Q.s δ 1 := by
    have hh : 0 < 1-2*δ := by linarith
    unfold start
    positivity
  filter_upwards [Ioo_mem_nhdsGT (half_pos hs'),Ioo_mem_nhdsGT one_pos] with u hu hu'
  intro x
  have he := formula_eq transition f hu.1 (by linarith [hu.2] : 2*u < start Q.s δ 1) x
  by_cases hx : x ∈ box Q
  · have ha : A x = 1 := A.one_of_mem_closedBall (box_outer Q hs hx)
    have hb : B u = 1 := B.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hu.1]
      exact hu'.2.le)
    simpa only [H, ha, hb, one_mul] using he
  have hz := macroscopic_off transition hs hd hδ hu.1 (shiftLaw f)
    (small_shiftLaw Q f le_rfl) hx
  change macroscopic transition Q δ (shiftLaw f) u x = B u * A x * formula transition Q δ f (u,x)
  rw [← he,hz,mul_zero]

end RoundDrop.Mollified
