-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.CompletedPaste
public import RoundDrop.BlowupShift
public import RoundDrop.Wall

@[expose] public section
noncomputable section
namespace RoundDrop.Completed

open RoundDrop.Faces

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

open Set HubbardSurface.Sec1

variable {ι : Type} [Fintype ι] {c : Layer d} {b s R : ℝ} {q : ι → Tile d} {u : Orbitals d}

def strip (d : Dim) (R : ℝ) :=
  {x : Space d | ∀ i, |x i| ≤ if i = firstAxis d then 1 else R}

lemma strip_vol (d : Dim) (hR : 1 ≤ R) :
    volume (strip d R) = ENNReal.ofReal (2 * (2*R)^(d.toNat-1)) := by
  let Q : Window d := ⟨0,LinearIsometryEquiv.refl ℝ _,R⟩
  have hr := zero_lt_one.trans_le hR
  have he : strip d R = Blowup.slab Q (Real.sqrt R⁻¹) := by
    ext x
    have hx : Q.coord x = x := by change x - 0 = x; rw [sub_zero]
    simp only [strip, Blowup.slab,mem_ofPred_eq,hx,Real.sq_sqrt (inv_pos.mpr hr).le]
    change (∀ i, |x i| ≤ if i = firstAxis d then 1 else R) ↔
      ∀ i, |x i| ≤ if i = firstAxis d then R⁻¹*R else R
    rw [inv_mul_cancel₀ hr.ne']
  rw [he, Blowup.slab_volume Q hr, Real.sq_sqrt (inv_pos.mpr hr).le, mul_assoc 2,
    show Q.s = R from rfl, inv_mul_cancel₀ hr.ne', mul_one]

def ceiling (d : Dim) := rhoStarConst d + aCost d

lemma ceiling_pos (d : Dim) : 0 < ceiling d :=
  add_pos (rhoStarConst_pos _) (exchangeDensity_pos _)

lemma wall_le (x : Space d) : bareDensity d x ≤ ceiling d := by
  have hn : ‖fderiv ℝ wall x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (wall_lip d)
  rw [bare_formula, ceiling]
  apply add_le_add
  · exact mul_le_of_le_one_right (rhoStarConst_pos _).le (pow_le_one₀ (norm_nonneg _) hn)
  apply mul_le_of_le_one_right (exchangeDensity_pos _).le
  split <;> nlinarith [sq_nonneg (wall x)]

lemma wall_off {x : Space d} (hx : x ∈ OptimalBalls.cube d.toNat R)
    (ho : x ∉ strip d R) : bareDensity d x = 0 := by
  have h : 1 < |x (firstAxis d)| := by
    by_contra! h
    apply ho
    intro i
    by_cases hi : i = firstAxis d
    · subst i
      rw [ite_eq_left rfl]
      exact h
    rw [ite_eq_right hi]
    exact (hx i).le
  have he : Continuous (fun x : Space d => x (firstAxis d)) :=
    (EuclideanSpace.proj (firstAxis d) : Space d →L[ℝ] ℝ).continuous
  rw [bare_formula]
  rcases lt_abs.mp h with h|h
  · have hp : wall =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [he.continuousAt.eventually (lt_mem_nhds h)] with z hz
      change 1 < z (firstAxis d) at hz
      simp [wall, max_eq_right (show -z (firstAxis d) ≤ 0 by linarith)]
    simp [hp.fderiv_eq, hp.eq_of_nhds, show ¬ x (firstAxis d) < 0 by linarith]
  · have hp : wall =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [he.continuousAt.eventually
        (gt_mem_nhds (show x (firstAxis d) < -1 by linarith))] with z hz
      change z (firstAxis d) < -1 at hz
      exact min_eq_left (le_max_of_le_left (by linarith))
    simp [hp.fderiv_eq, hp.eq_of_nhds, show x (firstAxis d) < 0 by linarith]

lemma bare_outside (hc : Enclosed c s (fun _ => b)) (hu : CoreSum c.core s q u) :
    ∀ᵐ x ∂volume, x ∉ covered s q → charge (repeatLayer c q b u) x = bareDensity d x := by
  filter_upwards [hu.outside] with x hx h
  obtain ⟨hr,hk⟩ := hx h
  have hψ := fill_off hc h
  have ho : x ∉ u.occupied := by change ¬ 0 < u.rho x; rw [hr]; exact lt_irrefl _
  have hm : x ∈ (repeatLayer c q b u).occupied ↔ x ∈ (bare d).occupied := by
    change (x ∈ u.occupied ∨ fill c q b x ≠ 0) ↔ (x ∈ (vacuum d).occupied ∨ wall x ≠ 0)
    simp [ho, hψ.eq_of_nhds]
  have he : (repeatLayer c q b u).occupied.indicator (fun _ => (1:ℝ)) x =
      (bare d).occupied.indicator (fun _ => (1:ℝ)) x := by
    by_cases hh : x ∈ (repeatLayer c q b u).occupied
    · rw [indicator_of_mem hh, indicator_of_mem (hm.mp hh)]
    rw [indicator_of_notMem hh, indicator_of_notMem (hm.not.mp hh)]
  rw [charge, bareDensity, he]
  simp only [Layer.kineticAt, Layer.rho, repeatLayer, bare,
    vacuum_kinetic, vacuum_rho, hr, hk, hψ.eq_of_nhds, hψ.fderiv_eq]

/-- The only charge outside the copies is that of the bare wall. Its
growth is of order R^(d-1), independently of the number of copies. -/
theorem outside_cost (hσ : 0 < sigma d) (hR : 1 ≤ R)
    (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R) (hu : CoreSum c.core s q u) :
    (∫ x in OptimalBalls.cube d.toNat R \ covered s q, charge (repeatLayer c q b u) x)
      ≤ 2 * (2*R)^(d.toNat-1) * ceiling d := by
  let A := toMeasurable volume (strip d R)
  let S := OptimalBalls.cube d.toNat R \ covered s q
  let f := A.indicator (fun _ => ceiling d)
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hv : volume A = ENNReal.ofReal (2 * (2*R)^(d.toNat-1)) :=
    (measure_toMeasurable _).trans (strip_vol d hR)
  have hi : Integrable f volume := (integrable_indicator_iff hA).mpr
    (integrableOn_const (hv.trans_ne ENNReal.ofReal_ne_top))
  have hn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x =>
    Set.indicator_nonneg (fun _ _ => (ceiling_pos d).le) x
  have hm : MeasurableSet S := (Faces.cube_meas d R).diff (measurable_covered s q)
  have hcost : IntegrableOn (charge (repeatLayer c q b u)) S volume :=
    (charge_integrable hσ hR (repeated_cell hc hq hu)).mono_set Set.sdiff_subset
  calc
    _ ≤ ∫ x in S, f x := by
      apply setIntegral_mono_on_ae hcost hi.integrableOn hm
      filter_upwards [bare_outside hc hu,hn] with x hx hnx h
      rw [hx h.2]
      by_cases ha : x ∈ strip d R
      · rw [show f x = ceiling d from Set.indicator_of_mem (subset_toMeasurable _ _ ha) _]
        exact wall_le _
      rw [wall_off h.1 ha]
      exact hnx
    _ ≤ ∫ x, f x := setIntegral_le_integral hi hn
    _ = _ := by
      have hr := zero_lt_one.trans_le hR
      unfold f
      rw [integral_indicator_const _ hA, smul_eq_mul, measureReal_def, hv,
        ENNReal.toReal_ofReal (by positivity)]

end RoundDrop.Completed
