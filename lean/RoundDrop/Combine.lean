-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.DefectBounds
public import RoundDrop.BlowupFinish
public import RoundDrop.Window
public import RoundDrop.PositionsCAR

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

theorem levels_of_rigidity (h : LocalRigidity d) : Targets.lemma_7_1 d :=
  level_results (levelLimit_of_localRigidity h)

theorem binding_of_rigidity (h : LocalRigidity d) (he : TwoTerms d) : Binding d :=
  binding_of_energy he (levelLimit_of_localRigidity h)

/-- The three geometric inputs concern an arbitrary finite-perimeter
set with prescribed volume. They involve no minimizing tuple or energy. -/
theorem lower_from_windows (hf : FaceTrials d)
    (hj : Joining d) (hcb : CompletedBound d) (hl : Compact.FixedTest d)
    (hm : Blowup.Extension d)
    (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → Blowup.CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Blowup.Tangent p x) : Lower d := by
  obtain ⟨_,_,hb⟩ := Size.energy_bounds d
  exact Blowup.lower hb (earlier d).size (surface_of_faces hf).1.1.le (lemma_2_1 d)
    hj hcb hl hβ hm hp htan

theorem holes_of_round (hr : RoundTheorem d) (hcar : Positions.CAR.Realization)
    (hlarge : ∀ C, SizeConstant d C → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, Positions.LargeCase d C j ζ) :
    HolesTheorem d :=
  holes_from_projected fun C hc => Positions.from_signed hc hr hcar (hlarge C hc)

theorem main_of_surfaces (hi : Isoperimetry d) (hf : FaceTrials d) (hl : Lower d)
    (hr : LocalRigidity d) (hcar : Positions.CAR.Realization)
    (hlarge : ∀ C, SizeConstant d C → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, Positions.LargeCase d C j ζ) :
    RoundTheorem d ∧ HolesTheorem d ∧ Binding d := by
  have h := round_of_surfaces hi hf hl
  exact ⟨h, holes_of_round h hcar hlarge, binding_of_rigidity hr h.2.1⟩

end RoundDrop
