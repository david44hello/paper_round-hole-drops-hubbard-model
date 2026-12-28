-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalFamily

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Matrix

namespace Variational
open Ortho Wave

variable {d : Dim} {j : ℕ} {F : Tuple d j} {a : ℕ → ℝ} {w : ℕ → Wave F}

/-- Pass from a representative in the form domain to its L² class. -/
def Wave.l2 (u : Wave F) : RoundDrop.Wave d := u.sob.1.toLp u.val

lemma Wave.inner_l2 (u v : Wave F) : ⟪u.l2, v.l2⟫_ℂ = mass u v :=
  Direct.gram_pair u.sob.1 v.sob.1

lemma Wave.l2_add (u v : Wave F) : (u.add v).l2 = u.l2 + v.l2 :=
  MemLp.toLp_add u.sob.1 v.sob.1

lemma Wave.l2_scale (u : Wave F) (z : ℂ) : (u.scale z).l2 = z • u.l2 :=
  MemLp.toLp_const_smul z u.sob.1

lemma Wave.mass_l2 (u : Wave F) : mass u u = (‖u.l2‖ ^ 2 : ℝ) := by
  rw [← inner_l2, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_pow]

lemma Wave.cost_nonneg (u : Wave F) : 0 ≤ orbitalCost F u.grad :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg (alpha_pos d).le (sq_nonneg _))

/-- The two properties of the family used in the completeness argument. -/
structure OrderedFamily (a : ℕ → ℝ) (w : ℕ → Wave F) : Prop where
  orth : ∀ i k, mass (w i) (w k) = if i = k then 1 else 0
  eigen : ∀ i, Eigen (a i) (w i)

namespace OrderedFamily

lemma of_frames (he : ∀ i, Eigen (a i) (w i))
    (hg : ∀ m, Frame F (pack (fun i : Fin m => w i.val))) : OrderedFamily a w := by
  refine ⟨fun i k => ?_, he⟩
  let p : Fin (i+k+1) := ⟨i, by omega⟩
  let q : Fin (i+k+1) := ⟨k, by omega⟩
  have h := (hg (i+k+1)).mass_wave p q
  have hpq : p = q ↔ i = k := Fin.ext_iff
  rw [if_congr hpq rfl rfl] at h
  exact h

variable (hw : OrderedFamily a w)
include hw

lemma orthonormal : Orthonormal ℂ (fun i => (w i).l2) :=
  orthonormal_iff_ite.mpr fun i k => (inner_l2 _ _).trans (hw.orth i k)

lemma first (ha : Levels F a) (hf : Competitor (whole d) F) (hj : 1 ≤ j) (m : ℕ) :
    First (fun i : Fin m => w i.val) := by
  refine ⟨fun i k => ?_, fun i => ?_⟩
  · simp only [hw.orth, Fin.val_inj]
  · rw [← ha.unique (levels_spec hf hj)]
    exact hw.eigen _

lemma cost (i : ℕ) : orbitalCost F (w i).grad = a i := by
  have he := hw.eigen i (w i)
  rw [Wave.residual, form_self, hw.orth, ite_eq_left rfl, mul_one, sub_eq_zero] at he
  exact Complex.ofReal_injective he

/-- A bounded sequence of levels would give a strongly convergent subsequence
of pairwise orthogonal unit spinors on the same compact support. -/
lemma unbounded (hf : Minimizes (whole d) F) (hj : 1 ≤ j) (M : ℝ) :
    ∃ n, M < a n := by
  by_contra! hb
  let S (n : ℕ) := pack (fun _ : Fin 1 => w n)
  have hs (n : ℕ) : Frame F (S n) := by
    refine ⟨fun _ => (w n).sob, ?_, (w n).fixed.mono fun _ hx _ => hx⟩
    ext i k
    change mass (w n) (w n) = _
    rw [hw.orth, ite_eq_left rfl, Subsingleton.elim i k, Matrix.one_apply_eq]
  have hm (n : ℕ) : kinetic (whole d) (S n) ≤ M := by
    rw [(hs n).trace hf.1.1, Fin.sum_univ_one]
    exact (hw.cost n).trans_le (hb n)
  have hc := ((HubbardRegion.lemma_2_5 d j hj).1.2 F hf).1
  obtain ⟨k,G,hk,hg,hconv⟩ := compact_frames hf.1.1 hc hs hm
  let u := hg.wave 0
  have ht : Tendsto (fun n => (w (k n)).l2) atTop (𝓝 u.l2) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (w (k n)).val)
      (fun n => (w (k n)).sob.1) u.val u.sob.1).mpr (hconv 0).1
  have ht' : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 ⟪u.l2,u.l2⟫_ℂ) := by
    refine (ht.inner (𝕜 := ℂ) (ht.comp (tendsto_add_atTop_nat 1))).congr fun n => ?_
    simp only [Function.comp_apply, inner_l2, hw.orth, ite_eq_right (hk (Nat.lt_succ_self n)).ne]
  have hu : mass u u = 1 := (hg.mass_wave 0 0).trans (ite_eq_left rfl)
  rw [inner_l2, hu] at ht'
  exact one_ne_zero (tendsto_nhds_unique ht' tendsto_const_nhds)

end OrderedFamily
end Variational

open Variational Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j} {a : ℕ → ℝ}

theorem Levels.ordered_family (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j) :
    ∃ (A : Matrix (Fin j) (Fin j) ℂ) (w : ℕ → Variational.Wave F), Aᴴ * A = 1 ∧
      pack (fun i : Fin j => w i.val) = corrected A F ∧ OrderedFamily a w := by
  obtain ⟨A,w,hA,hocc,he,hg⟩ := ha.eigenfamily hf hj
  exact ⟨A,w,hA,hocc,OrderedFamily.of_frames he (fun m => (hg m).1)⟩

/-- Discreteness for a fixed minimizer, including levels above the occupied space. -/
theorem Levels.tendsto_atTop (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j) :
    Tendsto a atTop atTop := by
  obtain ⟨_,_,_,_,hw⟩ := ha.ordered_family hf hj
  apply Filter.tendsto_atTop.mpr
  intro M
  obtain ⟨n,hn⟩ := hw.unbounded hf hj M
  exact (eventually_ge_atTop n).mono fun _ h => hn.le.trans (ha.1 h)

end RoundDrop
