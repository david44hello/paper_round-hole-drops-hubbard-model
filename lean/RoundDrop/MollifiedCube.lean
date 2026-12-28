-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.MollifiedIntegral

@[expose] public section
noncomputable section
namespace RoundDrop.Mollified

open RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

def unit (Q : Window d) : Window d := ⟨0,Q.U,1⟩

def inside (Q : Window d) (x : Space d) (r : ℝ) := {y | rad Q (x-y) < r}

/-- The dilated cube has been changed back to a unit cube. This formula
is smooth even when the radius variable passes through zero. -/
def mass (Q : Window d) (f : ContDiffBump (0 : Space d)) (p : ℝ × Space d) :=
  p.1^d.toNat * ∫ z in box (unit Q), f.normed volume (p.2 - Q.z - p.1 • z)

theorem smooth_mass (Q : Window d) (f : ContDiffBump (0 : Space d)) :
    ContDiff ℝ ∞ (mass Q f) := by
  let g (p : ℝ × Space d) (z : Space d) := f.normed volume (p.2 - Q.z - p.1 • z)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
    (f.contDiff_normed (μ := volume)).comp
      (show ContDiff ℝ ∞ (fun p : (ℝ × Space d) × Space d =>
        p.1.2 - Q.z - p.1.1 • p.2) by fun_prop)
  have hsub : box (unit Q) ⊆ closedBall (0 : Space d) 4 := by
    simpa only [outer,unit,mul_one] using box_outer (unit Q) (show (0:ℝ) < 1 by norm_num)
  exact (contDiff_fst.pow _).mul (smooth_integral (μ := volume)
    (isCompact_closedBall _ _) (box_meas _) hsub hg)

lemma inside_iff (Q : Window d) (x y : Space d) {r : ℝ} (hr : 0 < r) :
    y ∈ inside Q x r ↔ r⁻¹ • (x - Q.z - y) ∈ box (unit Q) := by
  have : Nonempty (Fin d.toNat) := ⟨firstAxis d⟩
  have he (i : Fin d.toNat) :
      |(unit Q).coord (r⁻¹ • (x - Q.z - y)) i| < (unit Q).s ↔ |Q.coord (x-y) i| < r := by
    simp only [unit, Window.coord, sub_zero, map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one, sub_right_comm x Q.z y]
  constructor
  · exact fun h i => (he i).mpr ((coord_le_rad Q (x-y) i).trans_lt h)
  intro h
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun k => |Q.coord (x-y) k|)
  change rad Q (x-y) < r
  unfold rad
  rw [← hi]
  exact (he i).mp (h i)

theorem mass_eq (Q : Window d) (f : ContDiffBump (0 : Space d)) (x : Space d)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, (inside Q x r).indicator (fun _ => (1:ℝ)) y ∂shiftLaw f) = mass Q f (r,x) := by
  let g := (box (unit Q)).indicator (fun z : Space d => f.normed volume (x - Q.z - r • z))
  have hvol : (∫ y, g (r⁻¹ • (x - Q.z - y))) = mass Q f (r,x) := by
    rw [integral_sub_left_eq_self (fun y => g (r⁻¹ • y)) volume (x - Q.z),
      Measure.integral_comp_inv_smul_of_nonneg volume g hr.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
    unfold g
    rw [integral_indicator (box_meas _)]
    rfl
  rw [← hvol, shiftLaw, integral_withDensity_eq_integral_toReal_smul
    f.continuous_normed.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (f.nonneg_normed y), smul_eq_mul]
  unfold g
  by_cases h : y ∈ inside Q x r
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((inside_iff Q x y hr).mp h), mul_one,
      smul_inv_smul₀ hr.ne', sub_sub_cancel]
  rw [Set.indicator_of_notMem h, Set.indicator_of_notMem ((inside_iff Q x y hr).not.mp h),
    mul_zero]

end RoundDrop.Mollified
