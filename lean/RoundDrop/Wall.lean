-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BareWall
public import RoundDrop.Slice
public import RoundDrop.Recovery

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped Classical
variable {d : Dim}

def linearWallDensity (d : Dim) (t : ℝ) :=
  if t ≤ 0 then rhoStarConst d + aCost d * (1 - t^2) else 0

theorem linearWallIntegral (d : Dim) :
    (∫ x in OptimalBalls.cube d.toNat 1, linearWallDensity d (x (firstAxis d))) =
      wallCost d * 2^(d.toNat - 1) := by
  rw [OptimalBalls.cube, cube_slice (firstAxis d) (linearWallDensity d)]
  exact congrArg (fun z => z * 2^(d.toNat - 1)) (wall_integral (rhoStarConst d) (aCost d))

def bareDensity (d : Dim) (x : Space d) :=
  (bare d).kineticAt x - kappaConst d * (bare d).rho x +
    aCost d * (bare d).occupied.indicator (fun _ => 1) x

theorem bare_formula (d : Dim) (x : Space d) :
    bareDensity d x = rhoStarConst d * ‖fderiv ℝ wall x‖ ^ 2 +
      aCost d * ((if x (firstAxis d) < 0 then 1 else 0) - wall x ^ 2) := by
  unfold bareDensity
  rw [bare_occupied]
  simp only [Layer.kineticAt, Layer.rho, bare, vacuum_kinetic, vacuum_rho, zero_add,
    Set.indicator_apply, Set.mem_ofPred_eq]
  ring

theorem wall_pointwise (hρ : 0 < rhoStarConst d) (ha : 0 < aCost d) (x : Space d)
    (hx : x ∈ OptimalBalls.cube d.toNat 1) :
    0 ≤ bareDensity d x ∧ bareDensity d x ≤ linearWallDensity d (x (firstAxis d)) := by
  rw [bare_formula]
  let t := x (firstAxis d)
  have ht : |t| < 1 := hx (firstAxis d)
  have hb : ‖fderiv ℝ wall x‖ ≤ if t ≤ 0 then (1:ℝ) else 0 :=
    wall_bound (firstAxis d) x ht
  have hw : wall x = max (-t) 0 :=
    min_eq_right (max_le (by linarith [(abs_lt.mp ht).1]) zero_le_one)
  have hi := (wall_range x).2
  have hq := (wall_range x).1
  unfold linearWallDensity
  change 0 ≤ _ ∧ _ ≤ if t ≤ 0 then _ else _
  by_cases hn : t ≤ 0
  · rw [ite_eq_left hn] at hb ⊢
    rw [max_eq_left (neg_nonneg.mpr hn)] at hw
    have hu := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hb (n := 2)) hρ.le
    have hn' : wall x ^ 2 = t ^ 2 := by rw [hw, neg_sq]
    have hv : (if x (firstAxis d) < 0 then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
    constructor
    · apply add_nonneg (by positivity) (mul_nonneg ha.le _)
      split
      · exact sub_nonneg.mpr (pow_le_one₀ hq hi)
      · have he : t = 0 := le_antisymm hn (le_of_not_gt (by assumption))
        simp [hw, he]
    · rw [hn']
      rw [mul_one] at hu
      exact add_le_add hu (mul_le_mul_of_nonneg_left (sub_le_sub_right hv _) ha.le)
  · rw [ite_eq_right hn] at hb ⊢
    have hzero := norm_le_zero_iff.mp hb
    have hp := le_of_not_ge hn
    have hh : ¬ x (firstAxis d) < 0 := not_lt_of_ge hp
    simp [hzero, hw, max_eq_right (neg_nonpos.mpr hp), hh]

theorem bare_upper (hρ : 0 < rhoStarConst d) (ha : 0 < aCost d) :
    (bare d).price 1 ≤ wallCost d := by
  let Q := OptimalBalls.cube d.toNat 1
  let g := fun x : Space d => linearWallDensity d (x (firstAxis d))
  have hint : IntegrableOn g Q volume := by
    by_contra h
    have he : (∫ x in Q, g x) = 0 := integral_undef h
    have hp : 0 < wallCost d := by unfold wallCost; positivity
    rw [show (∫ x in Q, g x) = _ from linearWallIntegral d] at he
    exact (ne_of_gt (by positivity : 0 < wallCost d * 2^(d.toNat - 1))) he
  have hm : MeasurableSet Q := by
    change MeasurableSet {x : Space d | ∀ i, |x i| < 1}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (isOpen_lt
      ((EuclideanSpace.proj i : Space d →L[ℝ] ℝ).continuous.abs) continuous_const).measurableSet
  have hp : ∀ᵐ x ∂volume.restrict Q, 0 ≤ bareDensity d x ∧ bareDensity d x ≤ g x :=
    (ae_restrict_mem hm).mono fun x hx => wall_pointwise hρ ha x hx
  have hle := integral_mono_of_nonneg (hp.mono fun _ h => h.1) hint (hp.mono fun _ h => h.2)
  rw [Layer.price, mul_one, div_le_iff₀ (by positivity)]
  exact hle.trans_eq (linearWallIntegral d)

end RoundDrop
