-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ContinuumCARLaw
public import RoundDrop.Targets

/-!
# Number fluctuations on a σ-finite space

The exchange integral for an additional coordinate gives the canonical
anticommutation identity in one sector (`RoundDrop.Fermions.Continuum.wedge_inner`).
Testing the centered observable against itself leaves a commutator on just
the first coordinate. The resulting quadratic inequality gives the stronger
probability estimate `RoundDrop.Fermions.Continuum.fluctuation_sharp` before
introducing the cutoff parameter.
-/

@[expose] public section
noncomputable section
namespace RoundDrop

/-- Lemma 7.2 for the position law of a Hilbert-valued antisymmetric wave. -/
theorem lemma_7_2 : Targets.lemma_7_2 := by
  intro X H _ μ _ _ _ _
  exact Fermions.Continuum.fluctuation μ H

end RoundDrop
