-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsImages

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

namespace Window
open HubbardSurface.Sec1 HubbardRegion.Discrete
variable {C w : ℝ} {c y : Space d}

lemma weight_mono {A B : Set (Space d)} (h : A ⊆ B) :
    weight d A ≤ weight d B :=
  measureReal_mono (Set.inter_subset_inter_left _ h)
    (measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top)

lemma weight_cut (A : Set (Space d)) : weight d (A ∩ domain d) = weight d A := by
  have h : referenceBall d ⊆ domain d := Metric.ball_subset_ball
    (by linarith [radius_pos (rhoStarConst_pos d)] : radius d ≤ 2*radius d)
  rw [weight,weight,Set.inter_assoc,Set.inter_eq_self_of_subset_right h]

lemma weight_gap {A B : Set (Space d)} (ha : MeasurableSet A) {ε : ℝ} (he : 0 < ε)
    (hg : volume (B \ A) ≤ ENNReal.ofReal ε) :
    weight d B - weight d A ≤ ε := by
  have hv : volume (B ∩ referenceBall d) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top
  have h1 : volume.real ((B ∩ referenceBall d) \ A) ≤ ε := by
    have hsub : (B ∩ referenceBall d) \ A ⊆ B \ A := fun _ hx => ⟨hx.1.1,hx.2⟩
    simpa only [measureReal_def,ENNReal.toReal_ofReal he.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hg)
  have h2 : volume.real ((B ∩ referenceBall d) ∩ A) ≤ weight d A :=
    measureReal_mono (show (B ∩ referenceBall d) ∩ A ⊆ A ∩ referenceBall d from
      fun _ hx => ⟨hx.2,hx.1.2⟩) (measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top)
  rw [sub_le_iff_le_add,weight,← measureReal_sdiff_add_inter ha hv]
  exact add_le_add h1 h2

/-- Take every union of a fixed number of Euclidean brackets. This gives
one finite family, with no dependence on the size of the torus or j. -/
theorem family (d : Dim) {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (F : Fin N → Set (Space d)),
      (∀ i, MeasurableSet (F i) ∧ F i ⊆ domain d ∧ volume (frontier (F i)) = 0) ∧
      ∀ (s : Sample) (w : ℝ), 0 < w → w*(2*radius d) ≤ s.L/2 →
      ∀ (c z : Space d) (t : ℝ),
        let A := mapPoint s c w ⁻¹' torusBall s z t
        ∃ i k, F i ⊆ A ∩ domain d ∧ A ∩ domain d ⊆ F k ∧ weight d (F k) - weight d (F i) ≤ ε := by
  classical
  let M := Fintype.card (Shifts d)
  have hp : 0 < (M:ℝ) := by unfold M Shifts; positivity
  have hd : 2 ≤ d.toNat := by cases d <;> decide
  obtain ⟨B,hB,hball⟩ := BallFamily.brackets hd (mul_pos (by norm_num : (0:ℝ)<2)
    (radius_pos (rhoStarConst_pos d))) (div_pos he hp)
  let I := Shifts d → ↥B
  let f := fun a : I => ⋃ i, (a i).val
  let e := Fintype.equivFin I
  have hm (a : I) : MeasurableSet (f a) :=
    MeasurableSet.iUnion fun i => (hB _ (a i).property).1
  refine ⟨Fintype.card I,f ∘ e.symm,fun i => ?_,?_⟩
  · let a := e.symm i
    refine ⟨hm a,Set.iUnion_subset fun k => (hB _ (a k).property).2.1,?_⟩
    have hsub : frontier (f a) ⊆ ⋃ i, frontier (a i).val := by
      simpa only [Finset.mem_univ,Set.iUnion_true] using
        Finset.univ.frontier_biUnion_subset (fun i => (a i).val)
    exact measure_mono_null hsub (measure_iUnion_null fun i => (hB _ (a i).property).2.2)
  intro s w hw hl c z t A
  obtain ⟨v,r,hv⟩ := images s hw hl c z t
  choose u hu b hb hlo hhi hg using fun i => hball (v i) r
  let a : I := fun i => ⟨u i,hu i⟩
  let q : I := fun i => ⟨b i,hb i⟩
  refine ⟨e a,e q,?_⟩
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  refine ⟨?_,?_,weight_gap (hm _) he ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi',hd'⟩ := hlo i hi
    exact ⟨(hv x hd').mpr ⟨i,hi'⟩,hd'⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (hv x hx.2).mp hx.1
    exact Set.mem_iUnion.mpr ⟨i,hhi i ⟨hi,hx.2⟩⟩
  have hsub : f q \ f a ⊆ ⋃ i, b i \ u i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.1
    exact Set.mem_iUnion.mpr ⟨i,hi,fun h => hx.2 (Set.mem_iUnion.mpr ⟨i,h⟩)⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => hg i)).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne']

end Window
end RoundDrop.Positions
