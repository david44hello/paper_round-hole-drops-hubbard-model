-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.StateTrace

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

variable {u : Orbitals d}

/-- One orbital, with the original support and spin kept fixed when
extracting finite subfamilies. -/
def perp (u : Orbitals d) (i : ℕ) := ∫ x, u.normal i x

def tilted (u : Orbitals d) (i : ℕ) :=
  u.gradEnergy i - thetaVal d * perp u i - kappaConst d

def gap (d : Dim) := alpha d - (1 - thetaVal d)

def changeSq (u : Orbitals d) (z : Space d) :=
  ∫ x, ‖u.magnet (x + z) - u.magnet x‖^2

def box (d : Dim) := {z : Space d | ∀ i, |z i| ≤ 1}

/-- Spectral expansion for the energy at 1−θ, including the chemical
potential term. There is no truncation of the occupied set. -/
lemma tilted_series (hu : u.IsState) :
    HasSum (fun i => u.ν i * tilted u i)
      (u.excess - gap d * (∫ x, u.D₂ x) - aCost d * volume.real u.occupied) := by
  have ht := hu.trial
  have hn : HasSum (fun i => u.ν i * perp u i) (∫ x, u.D₂ x) := by
    rw [hu.normal_integral.2]
    exact hu.normal_sum.hasSum
  have hs := (ht.total.hasSum.sub (hn.mul_left (gap d))).sub
    (ht.mass.hasSum.mul_left (kappaConst d))
  have he : (fun i => u.ν i * tilted u i) =
      fun i => u.ν i * u.orbitalCost i - gap d * (u.ν i * perp u i) - kappaConst d * u.ν i := by
    funext i
    rw [tilted, gap, perp, ← hu.split_cost i]
    ring
  rw [he, hu.excess_price, Orbitals.price, Orbitals.trace]
  convert hs using 1
  ring

/-- Fractional occupations cannot lower the energy below the infimum
over finite subfamilies. The test uses only strictly occupied orbitals. -/
lemma from_subfamilies {w e : ℕ → ℝ} {B T : ℝ} (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hs : HasSum (fun i => w i * e i) T)
    (h : ∀ S : Finset ℕ, (∀ i ∈ S, 0 < w i) → B ≤ ∑ i ∈ S, e i) : B ≤ T := by
  refine ge_of_tendsto hs (Eventually.of_forall fun S => ?_)
  let A := S.filter (fun i => 0 < w i ∧ e i ≤ 0)
  refine (h A (fun i hi => (Finset.mem_filter.mp hi).2.1)).trans ?_
  unfold A
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    simpa using mul_le_mul_of_nonpos_right (hw i).2 hi.2
  rename_i hi
  rcases (hw i).1.eq_or_lt with hw' | hw'
  · simp [← hw']
  exact mul_nonneg hw'.le (le_of_not_ge (fun hneg => hi ⟨hw',hneg⟩))

lemma box_measurable (d : Dim) : MeasurableSet (box d) := by
  unfold box
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (by fun_prop) measurable_const

lemma box_finite (d : Dim) : volume (box d) ≠ ⊤ := by
  have hb : box d ⊆ Metric.closedBall (0:Space d) (Real.sqrt d.toNat) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _),
      EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d.toNat, (1:ℝ) := Finset.sum_le_sum fun i _ =>
        by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (hz i) (n := 2)
      _ = _ := by simp
  exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hb)

lemma spin_average (hu : u.IsState) :
    IntegrableOn (changeSq u) (box d) volume ∧
    (∫ x, u.D₃ x) = ∫ z in box d, changeSq u z := by
  let ν := (volume : Measure (Space d)).restrict (box d)
  have : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ]
    exact (box_finite d).lt_top⟩
  have h1 := hu.magnet_bound.comp_fst ν
  have h2 := h1.comp_measurePreserving (measurePreserving_add_prod volume ν)
  have hi : Integrable (Function.uncurry
      (fun x z : Space d => ‖u.magnet (x+z) - u.magnet x‖^2)) (volume.prod ν) :=
    (h2.sub h1).integrable_norm_pow (p := 2) (by decide)
  exact ⟨hi.integral_prod_right, integral_integral_swap hi⟩

def averaged (d : Dim) (c : ℝ) := c / (volume.real (box d) + 1)

lemma averaged_pos {c : ℝ} (hc : 0 < c) : 0 < averaged d c := by
  unfold averaged
  positivity

lemma average_bound (hu : u.IsState) {c B : ℝ} (hc : 0 < c)
    (h : ∀ z ∈ box d, c * changeSq u z ≤ B) :
    averaged d c * (∫ x, u.D₃ x) ≤ B := by
  have hb : 0 ≤ B := (mul_nonneg hc.le (integral_nonneg (fun _ => sq_nonneg _))).trans
    (h 0 (by intro i; simp))
  obtain ⟨hi,he⟩ := spin_average hu
  have hh := integral_mono_ae (hi.const_mul c) (integrableOn_const (box_finite d) (C := B))
    ((ae_restrict_mem (box_measurable d)).mono h)
  rw [integral_const_mul, setIntegral_const, smul_eq_mul] at hh
  rw [averaged, he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hh,hb]

end RoundDrop.TiltCost
