-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpectralFullParseval

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate

variable {d : Dim} {j : ℕ} {F : Tuple d j} {a : ℕ → ℝ} {c : ℝ}

/-- All occurrences, including the unoccupied part of a degenerate level. -/
theorem Levels.finite_indices (ha : Levels F a) (hf : Minimizes (whole d) F)
    (hj : 1 ≤ j) (c : ℝ) : ∃ s : Finset ℕ, ∀ i, i ∈ s ↔ a i = c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ha.tendsto_atTop hf hj).eventually
    (eventually_gt_atTop c))
  refine ⟨(Finset.range N).filter (fun i => a i = c), fun i => ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun hi => ⟨lt_of_not_ge fun h => (hN i h).ne hi.symm, hi⟩⟩

namespace Variational
open Ortho Wave

/-- Weak solutions at a given real value, counted as L² classes so changes
on null sets cannot increase the dimension. -/
def eigenspace (hf : SobolevTuple (whole d) F) (c : ℝ) : Submodule ℂ (RoundDrop.Wave d) where
  carrier := {x | ∃ u : Wave F, Eigen c u ∧ u.l2 = x}
  zero_mem' := by
    have hz : H1 (whole d) 0 0 := by
      refine ⟨MemLp.zero, fun _ => ⟨MemLp.zero, locallyIntegrable_zero, locallyIntegrable_zero, ?_⟩⟩
      intros
      simp
    let z : Wave F := ⟨0,0,hz,Eventually.of_forall fun x => by simp⟩
    refine ⟨z.scale 0, fun v => ?_, by rw [l2_scale, zero_smul]⟩
    rw [residual_scale_left, map_zero, zero_mul]
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u.add v,fun x => by rw [residual_add_left hf,hu x,hv x,add_zero],l2_add u v⟩
  smul_mem' := by
    rintro b _ ⟨u,hu,rfl⟩
    exact ⟨u.scale b,fun x => by rw [residual_scale_left,hu x,mul_zero],l2_scale u b⟩

lemma Eigen.orthogonal {b : ℝ} {u v : Wave F} (hu : Eigen b u) (hv : Eigen c v)
    (h : b ≠ c) : mass u v = 0 := by
  have hv' : residual c u v = 0 := by rw [← residual_conj, hv u, map_zero]
  have he : (b : ℂ) * mass u v = (c : ℂ) * mass u v :=
    (sub_eq_zero.mp (hu v)).symm.trans (sub_eq_zero.mp hv')
  by_contra hn
  exact h (Complex.ofReal_injective (mul_right_cancel₀ hn he))

namespace OrderedFamily
variable {w : ℕ → Wave F} (hw : OrderedFamily a w)
include hw

/-- For an eigenvector the general expansion is a finite sum over precisely
the levels of the given value. -/
theorem eigen_expansion (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j)
    {s : Finset ℕ} (hs : ∀ i, i ∈ s ↔ a i = c) {u : Wave F} (hu : Eigen c u) :
    u.l2 = ∑ i ∈ s, mass (w i) u • (w i).l2 := by
  refine (hw.expansion ha hf hj u).unique (hasSum_sum_of_ne_finset_zero fun i hi => ?_)
  rw [(hw.eigen i).orthogonal hu (mt (hs i).mpr hi), zero_smul]

theorem eigenspace_eq (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j)
    {s : Finset ℕ} (hs : ∀ i, i ∈ s ↔ a i = c) :
    eigenspace hf.1.1.1 c = Submodule.span ℂ (Set.range fun i : s => (w i.val).l2) := by
  apply le_antisymm
  · rintro _ ⟨u,hu,rfl⟩
    rw [hw.eigen_expansion ha hf hj hs hu]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨w i.val, (hs i.val).mp i.property ▸ hw.eigen i.val, rfl⟩

end OrderedFamily
end Variational

open Variational

/-- The weak eigenvalues on the full form domain are exactly the variational levels. -/
theorem Levels.eigenvalue_iff (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j)
    (c : ℝ) : (∃ u : Variational.Wave F, Eigen c u ∧ u.l2 ≠ 0) ↔ ∃ i, a i = c := by
  obtain ⟨_,w,_,_,hw⟩ := ha.ordered_family hf hj
  constructor
  · rintro ⟨u,hu,hn⟩
    by_contra! h
    have hs : ∀ i, i ∈ (∅ : Finset ℕ) ↔ a i = c := fun i => by simp [h i]
    exact hn ((hw.eigen_expansion ha hf hj hs hu).trans (Finset.sum_empty))
  · rintro ⟨i,rfl⟩
    exact ⟨w i, hw.eigen i, hw.orthonormal.ne_zero i⟩

/-- Every finite enumeration of the indices at c counts its full geometric multiplicity. -/
theorem Levels.finrank_eigenspace (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j)
    {s : Finset ℕ} (hs : ∀ i, i ∈ s ↔ a i = c) :
    FiniteDimensional ℂ (eigenspace hf.1.1.1 c) ∧
    Module.finrank ℂ (eigenspace hf.1.1.1 c) = s.card := by
  obtain ⟨_,w,_,_,hw⟩ := ha.ordered_family hf hj
  rw [hw.eigenspace_eq ha hf hj hs]
  have ho : Orthonormal ℂ (fun i : s => (w i.val).l2) :=
    hw.orthonormal.comp _ Subtype.val_injective
  exact ⟨FiniteDimensional.span_of_finite _ (Set.finite_range _),
    (finrank_span_eq_card ho.linearIndependent).trans (Fintype.card_coe _)⟩

end RoundDrop
