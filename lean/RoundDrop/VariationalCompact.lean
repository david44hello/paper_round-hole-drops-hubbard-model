-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Variational
public import HubbardRegion.Pieces.RellichCube
public import HubbardRegion.Existence.Density

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho

variable {d : Dim} {j m : ℕ} {F : Tuple d j} {S : ℕ → Tuple d m} {G : Tuple d m}

/-- The pointwise line condition survives strong L² convergence. -/
lemma frame_limit (hs : ∀ n, Frame F (S n)) (hg : SobolevTuple (whole d) G)
    (hw : weakSequence volume S G) : Frame F G := by
  refine ⟨hg, ?_, ?_⟩
  · ext i k
    have ht := Direct.gram_limit (F := S) (fun n => (hs n).sob) hg (fun l => (hw l).1) i k
    simp_rw [fun n => (hs n).orth] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  obtain ⟨k,_,he⟩ := values_subseq (D := whole d) (F := S) (G := G) (fun i => (hw i).1)
  filter_upwards [he, ae_all_iff.mpr (fun n => (hs n).fixed)] with x hx hall i
  have ht := ((fibreMap F x).continuous_of_finiteDimensional.tendsto _).comp (hx i)
  exact tendsto_nhds_unique ht ((hx i).congr fun n => (hall (k n) i).symm)

/-- Rellich compactness on a common compact support for frames with bounded
kinetic trace. Phase volumes of the individual frames can vary. -/
theorem compact_frames (hf : Admissible (whole d) F)
    (hc : IsCompact (HubbardRegion.support (whole d) F))
    (hs : ∀ n, Frame F (S n)) {M : ℝ} (hm : ∀ n, kinetic (whole d) (S n) ≤ M) :
    ∃ (k : ℕ → ℕ) (G : Tuple d m), StrictMono k ∧ Frame F G ∧ weakSequence volume (S ∘ k) G := by
  have hz (n) (i : Fin m) : ∀ᵐ x ∂volume,
      x ∉ HubbardRegion.support (whole d) F → (S n).value i x = 0 := by
    filter_upwards [Slab.supported_phase F, (hs n).phase_le] with x hx hp hn
    exact zero_off_phase _ (fun hv => hn (hx (hp hv))) i
  have ha (n) : Admissible (whole d) (S n) :=
    ⟨(hs n).sob,(hs n).orth,((hs n).fibres hf.2.2).1⟩
  have hb (n) (i : Fin m) (a) :
      (∫ x, ‖(S n).grad i a x‖^2) ≤ M / (alpha d / 2) := by
    rw [le_div_iff₀ (half_pos (alpha_pos d)),mul_comm,← integral_const_mul]
    refine le_trans ?_ (hm n)
    rw [Direct.kinetic_eq Closure.chart_whole (hs n).sob]
    exact integral_mono (((((hs n).sob i).2 a).1.integrable_norm_pow
      (p := 2) (by decide)).const_mul _) (integrable_cost (hs n).sob)
      (fun x => Direct.coercive _ x i a)
  let C := max 1 (M / (alpha d / 2))
  have diag (I : Finset (Fin m)) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i ∈ I,
      ∃ u v, H1 (whole d) u v ∧ StrongL2 volume (fun n => (S (k n)).value i) u ∧
        ∀ a, WeakL2 volume (fun n => (S (k n)).grad i a) (v a) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i I _ ih =>
      obtain ⟨k,hk,hk'⟩ := ih
      obtain ⟨r,u,v,hr,h1,hu,hv⟩ := Pieces.compact_rellich hc
        (fun n => (S (k n)).value i) (fun n => (S (k n)).grad i) C
        (fun n => (hs _).sob i) (fun n => hz _ i)
        (fun n => ⟨(Direct.unit_mass (ha _) i).trans_le (le_max_left _ _),
          fun a => (hb _ i a).trans (le_max_right _ _)⟩)
      refine ⟨k ∘ r, hk.comp hr, fun l hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact ⟨u,v,h1,hu,hv⟩
      obtain ⟨f,g,hfg,hf',hg'⟩ := hk' l hl
      exact ⟨f,g,hfg,hf'.comp hr.tendsto_atTop,
        fun a w hw => (hg' a w hw).comp hr.tendsto_atTop⟩
  obtain ⟨k,hk,h⟩ := diag Finset.univ
  choose u v huv hu hv using fun i => h i (Finset.mem_univ i)
  let G : Tuple d m := ⟨u,v⟩
  have hw : weakSequence volume (S ∘ k) G := fun i => ⟨hu i,hv i⟩
  exact ⟨k,G,hk,frame_limit (fun n => hs _) huv hw,hw⟩

/-- On compact support every variational partial sum is attained. -/
theorem infTrace_attained (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (hc : IsCompact (HubbardRegion.support (whole d) F)) (m : ℕ) :
    ∃ G : Tuple d m, Frame F G ∧ kinetic (whole d) G = infTrace F m := by
  have h := infTrace_glb hf hj m
  obtain ⟨u,hu,ht,hu'⟩ := exists_seq_tendsto_sInf (nonempty hf hj m) ⟨_,h.1⟩
  choose S hs he using fun n => frame_of_mem (hu' n)
  obtain ⟨k,G,hk,hg,hw⟩ := compact_frames hf.1 hc hs
    (M := u 0) (fun n => (he n).trans_le (hu (Nat.zero_le n)))
  refine ⟨G,hg,le_antisymm ?_ (h.1 (hg.mem hf))⟩
  have hcl := Closure.closed_chart (j := m) (Closure.chart_whole (d := d))
  have hl := ((hcl (S ∘ k) G (fun n =>
    ⟨(hs _).sob,((hs _).fibres hf.1.2.2).1⟩) hg.sob hw).2 Set.univ MeasurableSet.univ).1
  simp only [localKinetic, Set.univ_inter] at hl
  change ∀ a < kinetic (whole d) G, ∀ᶠ n in atTop, a < kinetic (whole d) (S (k n)) at hl
  by_contra! hlt
  obtain ⟨a,ha,hag⟩ := exists_between hlt
  obtain ⟨n,hn,hn'⟩ := ((hl a hag).and
    ((ht.comp hk.tendsto_atTop).eventually_lt_const ha)).exists
  exact (hn.trans_eq (he _)).not_ge hn'.le

end Variational
end RoundDrop
