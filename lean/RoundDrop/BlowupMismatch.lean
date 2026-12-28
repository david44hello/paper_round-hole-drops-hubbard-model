-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupShift

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable {j : ℕ} {Q : Window d} {b y : Space d} {δ w t : ℝ} {F : Tuple d j}

def zone (p : LimitData d) (Q : Window d) (e : Exterior) (δ : ℝ)
    (P : Set (Space d)) :=
  ((box Q ∩ symmDiff P p.E) ∪ (box Q ∩ symmDiff p.E (Q.target e))) ∪
    (if e = .half then slab Q δ else ∅)

lemma zone_bound (p : LimitData d) (hs : 0 < Q.s) (e : Exterior) (δ : ℝ)
    (P : Set (Space d)) (hP : volume (symmDiff P p.E) ≠ ⊤) :
    volume (zone p Q e δ P) ≠ ⊤ ∧
    volume.real (zone p Q e δ P) ≤ volume.real (symmDiff P p.E) +
      errorVol p Q e + drift d e δ Q.s := by
  have hf : volume (box Q) ≠ ⊤ :=
    measure_ne_top_of_subset (box_outer Q hs) measure_closedBall_lt_top.ne
  have hh : volume (if e = .half then slab Q δ else ∅) ≠ ⊤ ∧
      volume.real (if e = .half then slab Q δ else ∅) ≤ drift d e δ Q.s := by
    unfold drift
    split
    · rw [measureReal_def, slab_volume Q hs]
      refine ⟨ENNReal.ofReal_ne_top, ?_⟩
      rw [ENNReal.toReal_ofReal (by positivity)]
      cases d <;> norm_num [Dim.toNat] <;> nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg Q.s)]
    · simp
  unfold zone
  constructor
  · exact (measure_union_lt_top (measure_union_lt_top
      (measure_mono Set.inter_subset_left |>.trans_lt hf.lt_top)
      (measure_mono Set.inter_subset_left |>.trans_lt hf.lt_top)) hh.1.lt_top).ne
  exact (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_mono Set.inter_subset_right hP) le_rfl)) hh.2)

lemma physical_volume (hj : 1 ≤ j) (b : Space d) (A : Set (Space d)) :
    volume (scaledPoint j b ⁻¹' A) =
      ENNReal.ofReal (stretch d j * surfaceScale d j) * volume A := by
  have hr := stretch_pos d hj
  have he : scaledPoint j b ⁻¹' A = (fun x => x + -b) ⁻¹'
      ((fun x => (stretch d j)⁻¹ • x) ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, scaledPoint, sub_eq_add_neg]
  rw [he, measure_preimage_add_right, Measure.addHaar_preimage_smul volume (inv_ne_zero hr.ne'),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr _),
    ← stretch_power, ← pow_succ', show d.toNat - 1 + 1 = d.toNat by cases d <;> decide]

lemma in_zone (p : LimitData d) (e : Exterior) (hj : 1 ≤ j) (hs : 0 < Q.s)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hy : SmallShift Q δ y)
    (ht : t < (1-δ)*Q.s*stretch d j) :
    (resize (moved Q j b y) t).band w ∩
      symmDiff (pureState F).occupied ((resize (moved Q j b y) t).target e) ⊆
      scaledPoint j b ⁻¹' zone p Q e δ (scaledPhase F b) := by
  rw [pure_region]
  rintro x ⟨hx,hd⟩
  obtain ⟨hbox,he⟩ := band_location hj hs hδ hδ' hy ht hx
  by_cases h : scaledPoint j b x ∈ (if e = .half then slab Q δ else ∅)
  · exact Or.inr h
  have hP : scaledPoint j b x ∈ scaledPhase F b ↔ x ∈ phase F := by
    change stretch d j • ((stretch d j)⁻¹ • (x-b)) + b ∈ phase F ↔ _
    rw [smul_inv_smul₀ (stretch_pos d hj).ne', sub_add_cancel]
  have htarget := he e h
  left
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_symmDiff, hP, hbox, ← htarget]
  rw [Set.mem_symmDiff] at hd
  tauto

/-- One integrable envelope for the discrepancy in every band sampled
at the given shift. Passing to the measurable hull avoids any choice of
pointwise representatives of the scaled phases. -/
theorem discrepancy_envelope (p : LimitData d) (e : Exterior) (hj : 1 ≤ j)
    (hs : 0 < Q.s) (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hy : SmallShift Q δ y)
    (w : ℝ) (hP : volume (symmDiff (scaledPhase F b) p.E) ≠ ⊤) :
    ∃ g : Space d → ℝ, Integrable g volume ∧ 0 ≤ᵐ[volume] g ∧
      (∫ x, g x) ≤ stretch d j * surfaceScale d j *
        (volume.real (symmDiff (scaledPhase F b) p.E) + errorVol p Q e + drift d e δ Q.s) ∧
      ∀ t < (1-δ)*Q.s*stretch d j,
        let T := resize (moved Q j b y) t
        volume.real (T.band w ∩ symmDiff (pureState F).occupied (T.target e)) ≤
          shell (moved Q j b y) 0 (4*w) g t := by
  let Z := zone p Q e δ (scaledPhase F b)
  let A := toMeasurable volume (scaledPoint j b ⁻¹' Z)
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  obtain ⟨hz,hv⟩ := zone_bound p hs e δ _ hP
  have ha : volume A ≠ ⊤ := by
    unfold A
    rw [measure_toMeasurable, physical_volume hj]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz
  let g := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable g volume :=
    (integrable_indicator_iff hA).mpr (integrableOn_const ha)
  have hn : 0 ≤ᵐ[volume] g := ae_of_all _ fun x => by
    change (0:ℝ) ≤ A.indicator _ x
    by_cases h : x ∈ A <;> simp [h]
  refine ⟨g,hi,hn,?_,?_⟩
  · unfold g
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def]
    unfold A
    have hL := stretch_pos d hj
    have hS := scale_pos d hj
    rw [measure_toMeasurable, physical_volume hj, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  intro t ht T
  have hsub : T.band w ∩ symmDiff (pureState F).occupied (T.target e) ⊆ A ∩ T.band w :=
    Set.subset_inter ((in_zone p e hj hs hδ hδ' hy ht).trans (subset_toMeasurable _ _))
      Set.inter_subset_left
  have hm : (∫ x in T.band w, g x) = volume.real (A ∩ T.band w) := by
    unfold g
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one,
      measureReal_restrict_apply hA]
  exact (measureReal_mono hsub (measure_ne_top_of_subset Set.inter_subset_left ha)).trans
    (hm.symm.trans_le (shell_majorant _ hi hn fun _ hx => band_visible hx))

end RoundDrop.Blowup
