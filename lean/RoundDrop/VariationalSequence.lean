-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalCompact
public import HubbardRegion.Variation.Complete

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho

variable {d : Dim} {j m : ℕ} {F : Tuple d j} {G : Tuple d m}

def Optimal (F : Tuple d j) (G : Tuple d m) : Prop :=
  Frame F G ∧ kinetic (whole d) G = infTrace F m

lemma split_first {T : Tuple d (m+1)} (hf : Admissible (whole d) F) (ht : Frame F T) :
    kinetic (whole d) T = orbitalCost F (T.grad 0) + kinetic (whole d) (rest T) := by
  rw [ht.trace hf, (rest_frame ht).trace hf, Fin.sum_univ_succ]
  rfl

lemma rest_prepend {n : ℕ} (T : Tuple d (n+1)) (G : Tuple d m) :
    rest (prepend T G) = G := by
  cases G
  rfl

/-- Every optimal frame can be extended by one orbital to another optimal
frame. In particular the construction is compatible with multiplicity. -/
theorem Optimal.extend (hg : Optimal F G) (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (hc : IsCompact (HubbardRegion.support (whole d) F)) :
    ∃ T : Tuple d (m+1), Optimal F T ∧ rest T = G := by
  obtain ⟨H,hh,he⟩ := infTrace_attained hf hj hc (m+1)
  obtain ⟨T,ht,hle,h0⟩ := orthogonal_first hf.1 hg.1 hh (Nat.lt_succ_self m)
  have hu := prepend_frame hg.1 ht h0
  have hlow := (infTrace_glb hf hj m).1 ((rest_frame ht).mem hf)
  refine ⟨_, ⟨hu, le_antisymm ?_ ((infTrace_glb hf hj _).1 (hu.mem hf))⟩, rest_prepend T G⟩
  rw [split_first hf.1 hu, rest_prepend, hg.2]
  rw [split_first hf.1 ht, he] at hle
  exact (add_le_add le_rfl hlow).trans hle

/-- Successive frames store the newest orbital at index zero. -/
structure OptimalSequence (F : Tuple d j) (U : ∀ n, Tuple d n) : Prop where
  optimal : ∀ n, Optimal F (U n)
  previous : ∀ n, rest (U (n+1)) = U n

theorem optimal_sequence (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (hc : IsCompact (HubbardRegion.support (whole d) F)) :
    ∃ U, OptimalSequence F U := by
  obtain ⟨G,hg,he⟩ := infTrace_attained hf hj hc 0
  let A := fun n => {T : Tuple d n // Optimal F T}
  have step (n : ℕ) (T : A n) : ∃ S : A (n+1), rest S.val = T.val := by
    obtain ⟨S,hs,hr⟩ := Optimal.extend T.property hf hj hc
    exact ⟨⟨S,hs⟩,hr⟩
  choose next hn using step
  let U : ∀ n, A n := Nat.rec (motive := A) ⟨G,hg,he⟩ next
  exact ⟨fun n => (U n).val, fun n => (U n).property, fun n => hn n (U n)⟩

lemma OptimalSequence.cost {U : ∀ n, Tuple d n} (h : OptimalSequence F U)
    (hf : Admissible (whole d) F) (m : ℕ) :
    orbitalCost F ((U (m+1)).grad 0) = levels F m := by
  have he := split_first hf (h.optimal (m+1)).1
  rw [h.previous, (h.optimal m).2, (h.optimal (m+1)).2] at he
  exact (eq_sub_iff_add_eq.mpr he.symm)

/-- For a minimizing tuple the compact support comes from F, Lemma 2.5. -/
theorem minimizer_sequence (hf : Minimizes (whole d) F) (hj : 1 ≤ j) :
    ∃ U, OptimalSequence F U :=
  optimal_sequence hf.1 hj (((HubbardRegion.lemma_2_5 d j hj).1.2 F hf).1)

end Variational

/-- Under the hypotheses of Lemma 7.1 each GLB is a minimum, even above
the highest occupied level. -/
theorem Levels.attained {d : Dim} {j : ℕ} {F : Tuple d j} {a : ℕ → ℝ}
    (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j) (m : ℕ) (hm : 1 ≤ m) :
    IsLeast (energiesOn F m) (∑ i ∈ Finset.range m, a i) := by
  obtain ⟨U,hu⟩ := Variational.minimizer_sequence hf hj
  refine ⟨?_, (ha.2 m hm).1⟩
  rw [(ha.2 m hm).unique (Variational.infTrace_glb hf.1 hj m), ← (hu.optimal m).2]
  exact (hu.optimal m).1.mem hf.1

end RoundDrop
