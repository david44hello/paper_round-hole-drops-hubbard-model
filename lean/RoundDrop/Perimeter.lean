-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BvDifference
public import RoundDrop.BvTranslation
public import RoundDrop.BvRelative
public import RoundDrop.VariationMeasure
public import RoundDrop.DirichletBound

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Blowup
variable {d : Dim}

/-- The only external geometric input to the surface lower bound:
the De Giorgi tangent half-space and density conclusions. -/
def DeGiorgi (d : Dim) : Prop :=
  ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → ∀ᵐ x ∂p.β, Tangent p x

theorem relative_isoperimetry (d : Dim) : VariationCube.Relative d :=
  VariationCube.relative d (VariationCube.translation d (VariationCube.difference d))

theorem perimeter_facts (hg : DeGiorgi d) : PerimeterFacts d :=
  ⟨fun _ => VarMeasure.exists_measure,relative_isoperimetry d,hg⟩

theorem lower_bound (d : Dim) (hg : DeGiorgi d) : Targets.proposition_5_2 d :=
  proposition_5_2 d (perimeter_facts hg)

theorem dirichlet_bound (d : Dim) (iso : Isoperimetry d) (hg : DeGiorgi d)
    (hf : OptimalBalls.FrankLarsonBall 1 d.toNat) :
    sigma d ≤ 1/4 * wallWeyl d * kappaConst d ^ ((d.toReal+1)/2) :=
  remark_4_2 d iso (perimeter_facts hg) hf

end RoundDrop
