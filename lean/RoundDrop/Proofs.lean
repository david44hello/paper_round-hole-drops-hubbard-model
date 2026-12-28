-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Remaining
public import RoundDrop.Joined
public import RoundDrop.Reduction

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

theorem lemma_3_2 (d : Dim) : Targets.lemma_3_2 d := joining d

theorem proposition_4_3 (d : Dim) : Targets.proposition_4_3 d := cube_after_join (joining d)

theorem proposition_5_2 (d : Dim) (bv : PerimeterFacts d) : Targets.proposition_5_2 d :=
  lower_after_join bv (joining d)

/-- Theorem 1.1 for d = 2 or 3, given sharp isoperimetry with rigidity,
the perimeter measure, the relative BV inequality on cubes and the De Giorgi
tangent and density conclusions. The three shape estimates use one center. -/
theorem theorem_1_1 (d : Dim) (iso : Isoperimetry d) (bv : PerimeterFacts d) :
    RoundTheorem d :=
  round_after_join iso bv (joining d)

/-- Theorem 1.2 for d = 2 or 3 under the same geometric hypotheses.
For each sufficiently large j the thresholds can depend on j.
Only the Hubbard model requires the extra volume restriction. -/
theorem theorem_1_2 (d : Dim) (iso : Isoperimetry d) (bv : PerimeterFacts d) :
    HolesTheorem d :=
  holes_from_roundness (theorem_1_1 d iso bv)

/-- Corollary 1.3 for d = 2 or 3. Both limits are stated under the geometric
hypotheses of Theorem 1.1. The first concerns fixed k ≥ 1 and the second
is uniform for ζj ≤ k ≤ j with fixed 0 < ζ < 1. -/
theorem corollary_1_3 (d : Dim) (iso : Isoperimetry d) (bv : PerimeterFacts d) :
    Binding d :=
  ⟨fixed_increment_unconditional d,uniform_merger (theorem_1_1 d iso bv).2.1⟩

end RoundDrop
