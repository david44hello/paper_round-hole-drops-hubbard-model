-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalEigen
public import RoundDrop.VariationalRotation

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho
open scoped Matrix

variable {d : Dim} {j m : ℕ} {F : Tuple d j} {G : Tuple d m}

lemma Optimal.rotate [NeZero m] (hg : Optimal F G) (hf : Competitor (whole d) F)
    (hj : 1 ≤ j) {A : Matrix (Fin m) (Fin m) ℂ} (ha : Aᴴ * A = 1) :
    Optimal F (corrected A G) := by
  have h := hg.1.rotate ha
  exact ⟨h, le_antisymm ((hg.1.rotate_le hf.1 ha).trans_eq hg.2)
    ((infTrace_glb hf hj m).1 (h.mem hf))⟩

/-- Split off one orbital from any optimal tuple, retaining optimality
for the remaining tuple. The rotation stays inside the original span. -/
lemma Optimal.remove {T : Tuple d (m+1)} (ht : Optimal F T)
    (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (hc : IsCompact (HubbardRegion.support (whole d) F)) :
    ∃ A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ, Aᴴ * A = 1 ∧
      Optimal F (rest (corrected A T)) := by
  obtain ⟨H,hh,he⟩ := infTrace_attained hf hj hc m
  obtain ⟨A,ha,h0⟩ := rotation_first hh ht.1 (Nat.lt_succ_self m)
  have h := ht.rotate hf hj ha
  have hr := rest_frame h.1
  have hp := prepend_frame hh h.1 h0
  have hle := (infTrace_glb hf hj (m+1)).1 (hp.mem hf)
  rw [← h.2,split_first hf.1 h.1,split_first hf.1 hp,rest_prepend,he] at hle
  exact ⟨A,ha,hr,le_antisymm (le_of_add_le_add_left hle) ((infTrace_glb hf hj m).1 (hr.mem hf))⟩

def Descending (F : Tuple d j) (G : Tuple d m) : Prop :=
  ∃ hg : Optimal F G, ∀ i : Fin m, Eigen (levels F i.rev.val) (hg.1.wave i)

theorem descending_basis (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (hc : IsCompact (HubbardRegion.support (whole d) F)) (hg : Optimal F G) :
    ∃ A : Matrix (Fin m) (Fin m) ℂ, Aᴴ * A = 1 ∧ Descending F (corrected A G) := by
  induction m with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    rw [corrected_one]
    exact ⟨hg, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨A,ha,hr⟩ := hg.remove hf hj hc
    obtain ⟨B,hb,he⟩ := ih hr
    have hu := unitary_mul ha (keepFirst_unitary hb)
    have ht := hg.rotate hf hj hu
    refine ⟨_,hu,ht,?_⟩
    rw [← rest_keepFirst,← corrected_mul] at he
    obtain ⟨hs,hs'⟩ := he
    intro i
    cases i using Fin.cases with
    | zero => exact first_eigen hf hj ht hs (fun i => ⟨_,hs' i⟩)
    | succ i =>
      rw [Fin.rev_succ]
      exact hs' i

theorem ordered_basis [NeZero m] (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (hc : IsCompact (HubbardRegion.support (whole d) F)) (hg : Optimal F G) :
    ∃ A : Matrix (Fin m) (Fin m) ℂ, Aᴴ * A = 1 ∧
      ∃ ht : Optimal F (corrected A G), ∀ i : Fin m, Eigen (levels F i.val) (ht.1.wave i) := by
  obtain ⟨A,ha,ht,he⟩ := descending_basis hf hj hc hg
  refine ⟨_,reverse_unitary ha,hg.rotate hf hj (reverse_unitary ha),fun i => ?_⟩
  have h := he i.rev
  rw [Fin.rev_rev] at h
  exact h

end Variational
end RoundDrop
