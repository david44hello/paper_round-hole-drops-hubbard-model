-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalExchange
public import RoundDrop.VariationalTrials

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j}

/-- The infimal trace on the form domain at each particle number. -/
def infTrace (F : Tuple d j) (m : ℕ) := sInf (energiesOn F m)

theorem infTrace_glb (hf : Competitor (whole d) F) (hj : 1 ≤ j) (m : ℕ) :
    IsGLB (energiesOn F m) (infTrace F m) := by
  refine isGLB_csInf (nonempty hf hj m) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨G, _, _, _, rfl⟩
  exact integral_nonneg (kineticDensity_nonneg G)

lemma infTrace_zero (hf : Competitor (whole d) F) (hj : 1 ≤ j) : infTrace F 0 = 0 := by
  obtain ⟨G,hg⟩ := frames hf.1 ⟨0,hj⟩ 0
  have h := infTrace_glb hf hj 0
  refine le_antisymm ((h.1 (hg.mem hf)).trans_eq ?_) (h.2 ?_)
  · simp [hg.trace hf.1]
  · rintro _ ⟨T, _, _, _, rfl⟩
    exact integral_nonneg (kineticDensity_nonneg T)

/-- Pass exchange to both infima via their greatest-lower-bound properties.
No minimizer for the two outer traces is needed. -/
theorem infTrace_convex (hf : Competitor (whole d) F) (hj : 1 ≤ j) (m : ℕ) :
    infTrace F (m+1) + infTrace F (m+1) ≤ infTrace F m + infTrace F (m+2) := by
  rw [← sub_le_iff_le_add]
  apply (infTrace_glb hf hj m).2
  intro p hp
  rw [sub_le_iff_le_add, add_comm p, ← sub_le_iff_le_add]
  apply (infTrace_glb hf hj (m+2)).2
  intro q hq
  obtain ⟨u,hu,v,hv,hle⟩ := exchange hf hp hq
  have h := infTrace_glb hf hj (m+1)
  rw [sub_le_iff_le_add, add_comm q]
  exact (add_le_add (h.1 hu) (h.1 hv)).trans hle

/-- Variational levels, indexed from zero. -/
def levels (F : Tuple d j) (m : ℕ) := infTrace F (m+1) - infTrace F m

theorem levels_spec (hf : Competitor (whole d) F) (hj : 1 ≤ j) : Levels F (levels F) := by
  constructor
  · apply monotone_nat_of_le_succ
    intro m
    unfold levels
    linarith only [infTrace_convex hf hj m]
  · intro m _
    unfold levels
    rw [Finset.sum_range_sub (infTrace F), infTrace_zero hf hj, sub_zero]
    exact infTrace_glb hf hj m

end Variational

/-- All variational partial sums determine the levels uniquely. -/
theorem Levels.unique {d : Dim} {j : ℕ} {F : Tuple d j} {a b : ℕ → ℝ}
    (ha : Levels F a) (hb : Levels F b) : a = b := by
  have he (m : ℕ) : ∑ i ∈ Finset.range m, a i = ∑ i ∈ Finset.range m, b i := by
    cases m with
    | zero => simp
    | succ m => exact (ha.2 _ (by omega)).unique (hb.2 _ (by omega))
  funext m
  have hs := he (m+1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, he m] at hs
  exact add_left_cancel hs

/-- Existence in Lemma 7.1, using discrete convexity of variational traces.
The construction works on the phase of any nonempty competitor. -/
theorem spectral_existence (d : Dim) : SpectralExistence d :=
  fun _ hj F hf => ⟨Variational.levels F, Variational.levels_spec hf.1 hj⟩

end RoundDrop
