-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Assembly
public import RoundDrop.Rigidity
public import RoundDrop.FacesPresent
public import RoundDrop.CompletedFaces

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

theorem lemma_2_3 (d : Dim) : Targets.lemma_2_3 d := local_rigidity d

theorem lemma_4_1 (d : Dim) : Targets.lemma_4_1 d :=
  (surface_of_faces (face_trials d)).1

theorem proposition_6_1 (d : Dim) : Targets.proposition_6_1 d :=
  (surface_of_faces (face_trials d)).2

theorem lemma_7_1 (d : Dim) : Targets.lemma_7_1 d :=
  levels_of_rigidity (local_rigidity d)

theorem completed_bound (d : Dim) : CompletedBound d :=
  Completed.of_faces (face_trials d)

variable {d : Dim}

theorem cube_after_join (h : Joining d) : Targets.proposition_4_3 d :=
  cube_of_joining h (completed_bound d)

theorem lower_after_join (hp : PerimeterFacts d) (h : Joining d) : Targets.proposition_5_2 d :=
  lower_from_layers hp (Faces.presentations d) h (completed_bound d)

theorem round_after_join (hi : Isoperimetry d) (hp : PerimeterFacts d)
    (h : Joining d) : RoundTheorem d :=
  round_of_surfaces hi (face_trials d) (lower_after_join hp h)

theorem fixed_increment_unconditional (d : Dim) : FixedIncrement d :=
  increment_of_levels (HubbardSurface.Sec1.exchangeDensity_pos d).le (alpha_pos d).le
    (attainment d) (spectral_existence d) (lemma_7_1 d).2.1

theorem binding_after_join (hi : Isoperimetry d) (hp : PerimeterFacts d)
    (h : Joining d) : Binding d :=
  binding_of_rigidity (local_rigidity d) (round_after_join hi hp h).2.1

theorem all_after_join (hi : Isoperimetry d) (hp : PerimeterFacts d)
    (h : Joining d)
    (hlarge : ∀ C, SizeConstant d C → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, Positions.LargeCase d C j ζ) :
    RoundTheorem d ∧ HolesTheorem d ∧ Binding d := by
  have hr := round_after_join hi hp h
  exact ⟨hr,theorem_1_2_of_large hr hlarge,binding_after_join hi hp h⟩

end RoundDrop
