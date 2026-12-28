-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupCubes
public import RoundDrop.ShellArea

@[expose] public section
noncomputable section
namespace RoundDrop.VariationCube

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Blowup

/-- Directional difference tested on a smooth function whose two
translated supports lie in the open cube. -/
def Difference (d : Dim) : Prop :=
  ∀ (E : Set (Space d)) (β : Measure (Space d)), Profile d E → PerimeterMeasure E β →
    ∀ (Q : Window d), 0 < Q.s → ∀ (z : Space d) (f : Space d → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
      (∀ x ∈ tsupport f, x ∈ box Q ∧ x + z ∈ box Q) →
        (∫ x in E, f x - f (x-z)) ≤ ‖z‖ * β.real (box Q)

def Cross {d : Dim} (E : Set (Space d)) (Q : Window d) (z : Space d) :=
  {x | x ∈ box Q ∧ x + z ∈ box Q ∧ x ∈ E ∧ x + z ∉ E}

/-- E-to-complement translation loss inside the cube. -/
def Translation (d : Dim) : Prop :=
  ∀ (E : Set (Space d)) (β : Measure (Space d)), Profile d E → PerimeterMeasure E β →
    ∀ (Q : Window d), 0 < Q.s → ∀ z : Space d,
      volume.real (Cross E Q z) ≤ ‖z‖ * β.real (box Q)

def Relative (d : Dim) : Prop :=
  ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p

end RoundDrop.VariationCube
