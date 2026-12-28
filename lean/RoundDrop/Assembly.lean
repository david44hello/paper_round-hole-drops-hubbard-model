-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SurfaceBounds
public import RoundDrop.SubsetCAR
public import RoundDrop.Mollified
public import RoundDrop.Shell

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

/-- Sharp lower bound once the joining and finite superposition
constructions have been supplied. -/
theorem lower_from_layers (hp : PerimeterFacts d) (hf : Faces.Presentations d)
    (hj : Joining d) (hc : CompletedBound d) : Lower d :=
  lower_from_cells hf hj hc (Mollified.extension d) hp

theorem theorem_1_1_of_layers (hi : Isoperimetry d) (hp : PerimeterFacts d)
    (hf : Faces.Presentations d) (hj : Joining d) (hc : CompletedBound d) : RoundTheorem d :=
  continuum_from_cells hi hp hf hj hc (Mollified.extension d)

theorem theorem_1_2_of_large (hr : RoundTheorem d)
    (hlarge : ∀ C, SizeConstant d C → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, Positions.LargeCase d C j ζ) :
    HolesTheorem d :=
  holes_of_round hr Positions.CAR.realization hlarge

theorem main_of_layers (hi : Isoperimetry d) (hp : PerimeterFacts d)
    (hf : Faces.Presentations d) (hj : Joining d) (hc : CompletedBound d)
    (hr : LocalRigidity d)
    (hlarge : ∀ C, SizeConstant d C → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, Positions.LargeCase d C j ζ) :
    RoundTheorem d ∧ HolesTheorem d ∧ Binding d :=
  main_of_surfaces hi (Faces.trials_of_presentations hf) (lower_from_layers hp hf hj hc)
    hr Positions.CAR.realization hlarge

end RoundDrop
