-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Combine
public import RoundDrop.SeaError
public import RoundDrop.FacesFrame

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Blowup
variable {d : Dim}

theorem tension_upper (h : Faces.Presentations d) :
    Targets.lemma_4_1 d ∧ Targets.proposition_6_1 d :=
  surface_of_faces (Faces.trials_of_presentations h)

/-- Classical facts about the perimeter measure in Euclidean space.
The hypotheses do not depend on the spinors, the excess or the lattice. -/
def PerimeterFacts (d : Dim) : Prop :=
  (∀ E, Profile d E → ∃ β, PerimeterMeasure E β) ∧
  (∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p) ∧
  (∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → ∀ᵐ x ∂p.β, Tangent p x)

theorem lower_from_cells (h : Faces.Presentations d) (hj : Joining d) (hc : CompletedBound d)
    (hm : Extension d) (hp : PerimeterFacts d) : Targets.proposition_5_2 d :=
  lower_from_windows (Faces.trials_of_presentations h) hj hc (localization_fixed d) hm
    hp.1 hp.2.1 hp.2.2

theorem continuum_from_cells (hi : Isoperimetry d) (hp : PerimeterFacts d)
    (h : Faces.Presentations d) (hj : Joining d) (hc : CompletedBound d)
    (hm : Extension d) : RoundTheorem d :=
  round_of_surfaces hi (Faces.trials_of_presentations h) (lower_from_cells h hj hc hm hp)

end RoundDrop
