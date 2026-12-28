-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalOccupied

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho
open Wave
open scoped Matrix

variable {d : Dim} {j m : ℕ} {F : Tuple d j}

def pack (v : Fin m → Wave F) : Tuple d m := ⟨fun i => (v i).val, fun i => (v i).grad⟩

def First (v : Fin m → Wave F) : Prop :=
  (∀ i k, mass (v i) (v k) = if i = k then 1 else 0) ∧
  ∀ i, Eigen (levels F i.val) (v i)

variable {v : Fin m → Wave F}

lemma First.frame (h : First v) : Frame F (pack v) := by
  refine ⟨fun i => (v i).sob, ?_, ae_all_iff.mpr fun i => (v i).fixed⟩
  ext i k
  rw [Matrix.one_apply]
  exact h.1 i k

lemma First.trace (h : First v) (hf : Admissible (whole d) F) :
    kinetic (whole d) (pack v) = ∑ i ∈ Finset.range m, levels F i := by
  rw [h.frame.trace hf, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := h.2 i (v i)
  rw [Wave.residual, form_self, h.1, ite_eq_left rfl, mul_one, sub_eq_zero] at he
  exact Complex.ofReal_injective he

lemma First.optimal (h : First v) (hf : Competitor (whole d) F) (hj : 1 ≤ j) :
    Optimal F (pack v) := by
  refine ⟨h.frame, ?_⟩
  rw [h.trace hf.1]
  unfold levels
  rw [Finset.sum_range_sub (infTrace F), infTrace_zero hf hj, sub_zero]

/-- Extend an ordered initial family while leaving each of its vectors fixed. -/
lemma First.extend (h : First v) (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (hc : IsCompact (HubbardRegion.support (whole d) F)) :
    ∃ w : Fin (m+1) → Wave F, First w ∧ ∀ i, w i.castSucc = v i := by
  obtain ⟨T,ht,hr⟩ := (h.optimal hf hj).extend hf hj hc
  have hs : ∃ hg : Optimal F (rest T), ∀ i, hg.1.wave i = v i := by
    rw [hr]
    exact ⟨h.optimal hf hj,fun _ => rfl⟩
  obtain ⟨hg,he⟩ := hs
  let u := ht.1.wave 0
  let w : Fin (m+1) → Wave F := Fin.snoc v u
  have hw (i) : w i.castSucc = v i := by simp [w]
  have hl : w (Fin.last m) = u := by simp [w]
  have hz (i) : mass (v i) u = 0 := by
    rw [← he i]
    change mass (ht.1.wave i.succ) (ht.1.wave 0) = _
    rw [ht.1.mass_wave, ite_eq_right (Fin.succ_ne_zero i)]
  refine ⟨w, ⟨?_,?_⟩, hw⟩
  · intro i k
    cases i using Fin.lastCases <;> cases k using Fin.lastCases
    · rw [hl,ite_eq_left rfl]
      exact (ht.1.mass_wave 0 0).trans (ite_eq_left rfl)
    · rename_i k
      rw [hl, hw, ← mass_conj, hz, map_zero, ite_eq_right (Fin.castSucc_ne_last k).symm]
    · rename_i i
      rw [hl,hw,hz,ite_eq_right (Fin.castSucc_ne_last i)]
    · simp only [hw,h.1,Fin.castSucc_inj]
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [hl]
      exact first_eigen hf hj ht hg (fun k => ⟨_,by rw [he k]; exact h.2 k⟩)
    | cast k =>
      rw [hw]
      exact h.2 k

theorem First.sequence {v : Fin j → Wave F} (h : First v)
    (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (hc : IsCompact (HubbardRegion.support (whole d) F)) :
    ∃ w : ℕ → Wave F, (∀ i : Fin j, w i.val = v i) ∧
      ∀ n : ℕ, First (fun i : Fin n => w i.val) := by
  let A := fun n => {u : Fin (j+n) → Wave F // First u}
  have step (n) (u : A n) : ∃ y : A (n+1), ∀ i : Fin (j+n), y.val i.castSucc = u.val i := by
    obtain ⟨y,hy,he⟩ := u.property.extend hf hj hc
    exact ⟨⟨y,hy⟩,he⟩
  choose next hn using step
  let U : ∀ n, A n := Nat.rec (motive := A) ⟨v,h⟩ next
  have hkeep (p n : ℕ) (hle : p ≤ n) (i : ℕ) (hi : i < j+p) :
      (U n).val ⟨i,by omega⟩ = (U p).val ⟨i,hi⟩ := by
    induction n, hle using Nat.le_induction with
    | base => rfl
    | succ n hpn ih => exact (hn n (U n) ⟨i,by omega⟩).trans ih
  let w (i : ℕ) := (U (i+1)).val ⟨i,by omega⟩
  have he (n i : ℕ) (hi : i < j+n) : w i = (U n).val ⟨i,hi⟩ :=
    (hkeep (i+1) (i+1+n) (by omega) i (by omega)).symm.trans
      (hkeep n (i+1+n) (by omega) i hi)
  refine ⟨w,fun i => he 0 i.val i.isLt,fun n => ⟨?_,?_⟩⟩
  · intro i k
    dsimp only
    rw [he n i.val (by omega),he n k.val (by omega),(U n).property.1]
    simp [Fin.ext_iff]
  · intro i
    dsimp only
    rw [he n i.val (by omega)]
    exact (U n).property.2 _

end Variational

open Variational Ortho
open scoped Matrix

/-- A single countable family realizes every variational level and partial
sum. Its occupied initial segment is a unitary rotation of F itself. -/
theorem Levels.eigenfamily {d : Dim} {j : ℕ} {F : Tuple d j} {a : ℕ → ℝ}
    (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j) :
    ∃ (A : Matrix (Fin j) (Fin j) ℂ) (w : ℕ → Variational.Wave F), Aᴴ * A = 1 ∧
      pack (fun i : Fin j => w i.val) = corrected A F ∧
      (∀ n, Eigen (a n) (w n)) ∧
      ∀ m, let G := pack (fun i : Fin m => w i.val)
           Frame F G ∧ EigenTuple (whole d) G (fun i => a i.val) ∧
           kinetic (whole d) G = ∑ i ∈ Finset.range m, a i := by
  rw [ha.unique (levels_spec hf.1 hj)]
  have : NeZero j := ⟨by omega⟩
  have hc := ((HubbardRegion.lemma_2_5 d j hj).1.2 F hf).1
  obtain ⟨A,hA,ht,he⟩ := ordered_basis hf.1 hj hc (optimal_self hf hj)
  have h : First ht.1.wave := ⟨ht.1.mass_wave, he⟩
  obtain ⟨w,hw,hs⟩ := h.sequence hf.1 hj hc
  refine ⟨A,w,hA,?_,fun n => (hs (n+1)).2 ⟨n,Nat.lt_succ_self n⟩,fun m => ?_⟩
  · simp_rw [hw]
    rfl
  exact ⟨(hs m).frame,eigenTuple_of_frame hf.1.1 (hs m).frame (hs m).2,(hs m).trace hf.1.1⟩

end RoundDrop
