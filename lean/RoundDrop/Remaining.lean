-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Verified
public import RoundDrop.PositionsLarge

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

/-- Both lattice models follow from roundness, including simultaneous
estimates on every ball at the same center. -/
theorem holes_from_roundness (hr : RoundTheorem d) : HolesTheorem d :=
  Positions.holes_of_round hr

/-- The three main conclusions from the local joining lemma and the
stated geometric inputs. -/
theorem results_of_joining (hi : Isoperimetry d) (hp : PerimeterFacts d) (hj : Joining d) :
    RoundTheorem d ∧ HolesTheorem d ∧ Binding d := by
  have hr := round_after_join hi hp hj
  exact ⟨hr,holes_from_roundness hr,binding_of_energy hr.2.1 (lemma_7_1 d).2.1⟩

end RoundDrop
