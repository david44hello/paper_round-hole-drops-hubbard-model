-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ShellArea
public import RoundDrop.StateTrace

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Splice (shell turnZone)
open Metric
namespace Shell

variable {d : Dim} {Q : Window d} {w C : ℝ} {u : Orbitals d}

lemma surrounds (hw : 1 ≤ w) {x : Space d} (hx : x ∈ turnZone Q w) :
    ball x 1 ⊆ {y | 0 ≤ Q.depth y ∧ Q.depth y ≤ 4*w} := by
  intro y hy
  have hd := (depth_lip Q).dist_le_mul y x
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le] at hd
  have hm := mem_ball.mp hy
  exact ⟨by linarith [hx.1,hd.1],by linarith [hx.2,hd.2]⟩

def margin (Q : Window d) (w : ℝ) := {x | 0 ≤ Q.depth x ∧ Q.depth x ≤ 4*w}

lemma adjacent_area (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) :
    volume (margin Q w) ≠ ⊤ ∧ volume.real (margin Q w) ≤ 512*w*Q.s^(d.toNat-1) := by
  have hi : margin Q w ⊆ (tile Q).box (Q.s+4*w) \ (tile Q).box (Q.s-4*w) := by
    rintro x ⟨h₁,h₂⟩
    rw [depth] at h₁ h₂
    refine ⟨in_box (by linarith),fun h => ?_⟩
    have hx : Blowup.rad Q x < Q.s - 4*w := by
      have : Nonempty (Fin d.toNat) := ⟨firstAxis d⟩
      obtain ⟨i,he⟩ := exists_eq_ciSup_of_finite (f := fun i => |Q.coord x i|)
      exact he.symm.trans_lt (h i)
    linarith
  have hp : 0 ≤ Q.s + 4*w := by linarith [room hw hs]
  have hn : 0 ≤ Q.s - 4*w := by linarith [room hw hs]
  have hm : (tile Q).box (Q.s-4*w) ⊆ (tile Q).box (Q.s+4*w) :=
    fun _ hx i => lt_trans (hx i) (by linarith)
  have hfin := box_ne Q hp
  have hd := measure_ne_top_of_subset (@Set.sdiff_subset _ ((tile Q).box (Q.s + 4*w))
    ((tile Q).box (Q.s-4*w))) hfin
  refine ⟨measure_ne_top_of_subset hi hd,(measureReal_mono hi hd).trans ?_⟩
  rw [measureReal_sdiff hm ((tile Q).measurable_box _) hfin,measureReal_def,measureReal_def,
    (tile Q).volume_box hp,(tile Q).volume_box hn,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  exact power_delta d hw (room hw hs)

lemma average (g : Space d → ℝ) (hi : Integrable g volume) (hn : ∀ x, 0 ≤ g x)
    {A D : Set (Space d)} (ha : MeasurableSet A) (hd : volume D ≠ ⊤)
    (hb : ∀ x ∈ A, ball x 1 ⊆ D)
    (hC : ∀ y, (∫ x in ball y 1, g x) ≤ C) :
    volume.real (ball (0 : Space d) 1) * (∫ x in A, g x) ≤ volume.real D * C := by
  let μ := (volume : Measure (Space d)).restrict D
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hd
  let F (y x : Space d) := (ball y 1).indicator g x
  have hiF : Integrable (Function.uncurry F) (μ.prod volume) := by
    let B := {p : Space d × Space d | dist p.2 p.1 < 1}
    have hm : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
    exact (hi.comp_snd μ).indicator hm
  have hj (x : Space d) : (∫ y, F y x ∂μ) = μ.real (ball x 1) * g x := by
    have he : (fun y => F y x) = (ball x 1).indicator (fun _ => g x) := by
      funext y
      simp only [F,Set.indicator,mem_ball,dist_comm x y]
    rw [he,integral_indicator_const _ measurableSet_ball,smul_eq_mul]
  have hh : (∫ x, ∫ y, F y x ∂μ) ≤ volume.real D * C := by
    rw [← integral_integral_swap hiF]
    refine (integral_mono hiF.integral_prod_left (integrable_const C) (fun y => ?_)).trans_eq ?_
    · change (∫ x, (ball y 1).indicator g x) ≤ C
      rw [integral_indicator measurableSet_ball]
      exact hC y
    exact (setIntegral_const _).trans (smul_eq_mul _ _)
  refine le_trans ?_ hh
  rw [← integral_indicator ha,← integral_const_mul]
  refine integral_mono ((hi.indicator ha).const_mul _) hiF.integral_prod_right fun x => ?_
  change _ ≤ ∫ y, F y x ∂μ
  rw [hj]
  by_cases hx : x ∈ A
  · have he : μ.real (ball x 1) = volume.real (ball (0 : Space d) 1) := by
      rw [measureReal_def,show μ = volume.restrict D from rfl,Measure.restrict_apply measurableSet_ball,
        Set.inter_eq_self_of_subset_left (hb x hx)]
      simpa only [one_pow,one_mul,measureReal_def] using ball_volume_formula x one_pos
    rw [he,Set.indicator_of_mem hx]
  rw [Set.indicator_of_notMem hx,mul_zero]
  exact mul_nonneg measureReal_nonneg (hn _)

theorem kinetic (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (hu : u.IsState)
    (hc : u.UnitBound C) (hC : 0 < C) :
    (∫ x in turnZone Q w, u.kineticAt x) / w^2 ≤
      (512*C/volume.real (ball (0 : Space d) 1)) * (Q.s^(d.toNat-1)/w) := by
  have hp : 0 < w := by linarith
  have hv := unit_volume_pos d
  obtain ⟨hd,ha⟩ := adjacent_area hw hs
  have hn (x) : 0 ≤ u.kineticAt x :=
    tsum_nonneg fun i => mul_nonneg (hu.weights i).1 (u.orbital_nonneg i x)
  have hh := (average _ hu.trial.kinetic_integral.1 hn (turn_meas Q w) hd
    (fun _ hx => surrounds hw hx) hc).trans (mul_le_mul_of_nonneg_right ha hC.le)
  field_simp
  linarith only [hh]

end Shell

end RoundDrop
