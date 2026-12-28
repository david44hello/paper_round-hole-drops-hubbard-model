-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationCube

@[expose] public section
noncomputable section
namespace RoundDrop.VariationCube

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Blowup Metric

variable {d : Dim} {E : Set (Space d)} {Q : Window d}

/-- Slice the pairs in opposite phases by their displacement. -/
private lemma cross_integral (hE : MeasurableSet E) (Q : Window d) :
    volume (box Q ∩ E) * volume (box Q \ E) = ∫⁻ z, volume (Cross E Q z) := by
  let A := (box Q ∩ E) ×ˢ (box Q \ E)
  have hA : MeasurableSet A := ((box_meas Q).inter hE).prod ((box_meas Q).diff hE)
  have hp := measurePreserving_prod_add (volume : Measure (Space d)) volume
  rw [← Measure.prod_prod, ← hp.measure_preimage hA.nullMeasurableSet,
    Measure.prod_apply_symm (hp.measurable hA)]
  apply lintegral_congr
  intro z
  congr 1
  ext x
  change (x ∈ box Q ∧ x ∈ E) ∧ x + z ∈ box Q ∧ x + z ∉ E ↔ _
  exact and_and_and_comm.trans and_assoc

/-- Both endpoints are within distance 4s of the center. -/
private lemma cross_ball (hs : 0 < Q.s) {x z : Space d} (hx : x ∈ Cross E Q z) :
    z ∈ ball (0 : Space d) (9 * Q.s) := by
  have h₁ : dist x Q.z ≤ 4 * Q.s := box_outer Q hs hx.1
  have h₂ : dist (x + z) Q.z ≤ 4 * Q.s := box_outer Q hs hx.2.1
  rw [mem_ball, dist_zero_right, ← dist_self_add_left z x]
  exact (dist_triangle_right _ _ Q.z).trans_lt (by linarith)

/-- Bound the displacement ball by the centered cube of the same radius. -/
private lemma displacement_volume (hs : 0 < Q.s) :
    volume.real (ball (0 : Space d) (9 * Q.s)) ≤ 9 ^ d.toNat * (2 * Q.s) ^ d.toNat := by
  let q : Faces.Tile d := ⟨0, Q.U⟩
  have hr : 0 ≤ 9 * Q.s := by positivity
  have hsub : ball (0 : Space d) (9 * Q.s) ⊆ q.box (9 * Q.s) := by
    intro z hz i
    have hi := PiLp.norm_apply_le (q.coord z) i
    rw [Real.norm_eq_abs] at hi
    apply hi.trans_lt
    simpa only [Faces.Tile.coord, q, LinearIsometryEquiv.norm_map, dist_eq_norm] using
      (mem_ball.mp hz)
  have hfin : volume (q.box (9 * Q.s)) ≠ ⊤ := by
    rw [q.volume_box hr]
    exact ENNReal.ofReal_ne_top
  refine (measureReal_mono hsub hfin).trans ?_
  rw [measureReal_def, q.volume_box hr, ENNReal.toReal_ofReal (by positivity),
    ← mul_pow, show 2 * (9 * Q.s) = 9 * (2 * Q.s) by ring]

/-- Integrate the translation loss on the ball of possible displacements. -/
private lemma phase_product (hE : MeasurableSet E) (hs : 0 < Q.s) {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ z, volume.real (Cross E Q z) ≤ ‖z‖ * b) :
    volume.real (box Q ∩ E) * volume.real (box Q \ E) ≤
      (18 * 9 ^ d.toNat) * Q.s * b * ((2 * Q.s) ^ d.toNat / 2) := by
  let B := ball (0 : Space d) (9 * Q.s)
  let C := 9 * Q.s * b
  have hC : 0 ≤ C := by unfold C; positivity
  have hprod : volume (box Q ∩ E) * volume (box Q \ E) ≤ ENNReal.ofReal C * volume B := by
    rw [cross_integral hE, ← lintegral_indicator_const (show MeasurableSet B from measurableSet_ball)]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz]
      have hfin : volume (Cross E Q z) ≠ ⊤ :=
        measure_ne_top_of_subset (fun _ hx => hx.1) (Shell.box_ne Q hs.le)
      have hn : ‖z‖ < 9 * Q.s := by simpa only [dist_zero_right] using mem_ball.mp hz
      exact (ENNReal.le_ofReal_iff_toReal_le hfin hC).mpr
        ((ht z).trans (mul_le_mul_of_nonneg_right hn.le hb))
    · have hempty : Cross E Q z = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hx => hz (cross_ball hs hx)
      rw [hempty, measure_empty, Set.indicator_of_notMem hz]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (show volume B ≠ ⊤ from measure_ball_ne_top)) hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hr
  refine hr.trans ((mul_le_mul_of_nonneg_left (displacement_volume hs) hC).trans ?_)
  unfold C
  exact le_of_eq (by ring)

private lemma smaller_phase {a b V M : ℝ} (ha : 0 ≤ a) (hv : 0 < V)
    (hsum : a + b = V) (hle : a ≤ b) (hp : a * b ≤ M * (V / 2)) : a ≤ M := by
  apply (mul_le_mul_iff_left₀ (half_pos hv)).mp
  exact (mul_le_mul_of_nonneg_left (by linarith only [hsum, hle] : V / 2 ≤ b) ha).trans hp

/-- The relative BV inequality for indicators, choosing the larger phase as exterior. -/
theorem relative (d : Dim) (h : Translation d) : Relative d := by
  intro p hE hβ
  refine ⟨18 * 9 ^ d.toNat, by positivity, fun Q hs => ?_⟩
  have hp := phase_product hE.1 hs measureReal_nonneg (h p.E p.β hE hβ Q hs)
  have hvol : volume (box Q) = ENNReal.ofReal ((2 * Q.s) ^ d.toNat) :=
    (Shell.tile Q).volume_box hs.le
  have hv : 0 < (2 * Q.s) ^ d.toNat := by positivity
  have hsum := measureReal_inter_add_sdiff hE.1 (show volume (box Q) ≠ ⊤ from Shell.box_ne Q hs.le)
  rw [show volume.real (box Q) = (2 * Q.s) ^ d.toNat by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal hv.le]] at hsum
  rcases le_total (volume.real (box Q ∩ p.E)) (volume.real (box Q \ p.E)) with hle | hle
  · refine ⟨.empty, by decide, ?_⟩
    have he : symmDiff p.E (Q.target .empty) = p.E := by
      ext x
      simp [Set.mem_symmDiff, Window.target]
    rw [errorVol, he]
    exact smaller_phase measureReal_nonneg hv hsum hle hp
  · refine ⟨.full, by decide, ?_⟩
    have he : box Q ∩ symmDiff p.E (Q.target .full) = box Q \ p.E := by
      ext x
      simp [Set.mem_symmDiff, Window.target]
    rw [errorVol, he]
    rw [add_comm] at hsum
    rw [mul_comm] at hp
    exact smaller_phase measureReal_nonneg hv hsum hle hp

end RoundDrop.VariationCube
