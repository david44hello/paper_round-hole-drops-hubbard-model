-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityRoot

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals
open HubbardSurface.Sec1

variable {d : Dim}

def scale (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
lemma scale_le (n : ℕ) : scale n ≤ 1 := inv_le_one_of_one_le₀
  (le_add_of_nonneg_left (Nat.cast_nonneg _))

lemma scale_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n : ℕ => (le_add_of_nonneg_right
    zero_le_one : (n : ℝ) ≤ (n:ℝ)+1)) tendsto_natCast_atTop_atTop)

lemma surface_null (d : Dim) : ∀ᵐ x : Space d ∂volume, OptimalBalls.kin x ≠ kappaConst d := by
  let R := Real.sqrt (kappaConst d) / (2 * Real.pi)
  have hk := kappaConst_pos d
  have hR : 0 < R := by unfold R; positivity
  have hz := Measure.addHaar_sphere_of_ne_zero volume (0 : Space d) hR.ne'
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx he
  apply hx
  rw [Metric.mem_sphere,dist_zero_right]
  unfold R
  rw [← he,OptimalBalls.kin,Real.sqrt_sq (by positivity)]
  field_simp

def gap (a : Mode d) (n : ℕ) (x : Space d) :=
  symbol a x - (seaBand d).indicator (symbol a) x - (high x : ℂ) * ratio a (scale n) x

lemma gap_meas (a : Mode d) (n : ℕ) : Measurable (gap a n) := by
  have hs : Continuous (symbol a) := by cases a <;> unfold symbol <;> fun_prop
  have hh : Continuous (fun x : Space d => (high x : ℂ)) := by unfold high OptimalBalls.kin; fun_prop
  exact (hs.measurable.sub (hs.measurable.indicator (band_measurable d _))).sub
    (hh.measurable.mul (ratio_cont a (scale_pos n)).measurable)

lemma gap_zero_low (a : Mode d) (n : ℕ) {x : Space d} (hx : x ∈ seaBand d) :
    gap a n x = 0 := by
  have he : high x = 0 := by
    rw [high,max_eq_right (sub_nonpos.mpr (le_of_lt hx)),Real.sqrt_zero]
  simp [gap,hx,he]

lemma gap_zero_high (a : Mode d) (n : ℕ) {x : Space d} (hx : scale n ≤ high x) :
    gap a n x = 0 := by
  have hn : x ∉ seaBand d := by
    intro h
    rw [high,max_eq_right (sub_nonpos.mpr (le_of_lt h)),Real.sqrt_zero] at hx
    exact (scale_pos n).not_ge hx
  have he := root_cancel a (scale_pos n) x
  rw [root,max_eq_right hx,← Complex.coe_smul,smul_eq_mul] at he
  rw [gap,Set.indicator_of_notMem hn,sub_zero,he,sub_self]

def outerBall (d : Dim) := band d (kappaConst d + 1)

lemma gap_bound (a : Mode d) (n : ℕ) (x : Space d) :
    ‖gap a n x‖^2 ≤ (outerBall d).indicator (fun y => ‖symbol a y‖^2) x := by
  by_cases ho : x ∈ outerBall d
  · rw [Set.indicator_of_mem ho]
    by_cases hl : x ∈ seaBand d
    · rw [gap_zero_low a n hl,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    have hn : 0 ≤ high x := Real.sqrt_nonneg _
    have hpos := root_pos (scale_pos n) x
    have hc : high x * (root (scale n) x)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_one hpos]
      exact le_max_right _ _
    have he : gap a n x = (1 - high x * (root (scale n) x)⁻¹) • symbol a x := by
      rw [gap,Set.indicator_of_notMem hl,sub_zero,ratio,← smul_eq_mul,Complex.coe_smul,
        smul_smul,sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hc)]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hc) (norm_nonneg (symbol a x)))
      (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _
        (mul_nonneg hn (inv_nonneg.mpr hpos.le)))) 2
  have hle : 1 ≤ high x := by
    have hx : kappaConst d + 1 ≤ OptimalBalls.kin x := le_of_not_gt ho
    rw [high,Real.le_sqrt (by norm_num) (by positivity)]
    exact le_trans (by linarith) (le_max_left _ _)
  rw [Set.indicator_of_notMem ho,gap_zero_high a n ((scale_le n).trans hle)]
  simp

lemma outer_int (a : Mode d) :
    Integrable ((outerBall d).indicator (fun y => ‖symbol a y‖^2)) volume := by
  have hc : Continuous (symbol a) := by cases a <;> unfold symbol <;> fun_prop
  apply (integrable_indicator_iff (band_measurable d _)).mpr
  rw [band_eq (show 0 < kappaConst d + 1 from add_pos (kappaConst_pos d) one_pos)]
  exact ((hc.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

lemma gap_mem (a : Mode d) (n : ℕ) : MemLp (gap a n) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (gap_meas a n).aestronglyMeasurable).mpr
    ((outer_int a).mono' ((gap_meas a n).aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (gap_bound a n x)))

theorem gap_small (a : Mode d) : Tendsto (fun n => ∫ x, ‖gap a n x‖^2) atTop (𝓝 0) := by
  rw [← integral_zero (α := Space d) (μ := volume) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((gap_meas a n).aestronglyMeasurable.norm.pow 2)) (outer_int a)
    (fun n => Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (gap_bound a n x)) ?_
  filter_upwards [surface_null d] with x hx
  rcases hx.lt_or_gt with h|h
  · simp [gap_zero_low a _ (show x ∈ seaBand d from h)]
  have hp : 0 < high x := Real.sqrt_pos.mpr ((sub_pos.mpr h).trans_le (le_max_left _ _))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [scale_zero.eventually_lt_const hp] with n hn
  simp [gap_zero_high a n hn.le]

end Rigidity
end RoundDrop
