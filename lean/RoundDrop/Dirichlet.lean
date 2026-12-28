-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Core
public import OptimalBalls.Defs

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open OptimalBalls
namespace Flat

def Riesz (d : Dim) (t θ : ℝ) :=
  rieszMean 1 (dilate t (unitBall d.toNat)) θ

def lead (d : Dim) (θ : ℝ) := weylConst 1 d.toNat * θ^(1+(d.toNat:ℝ)/2)
def coeff (d : Dim) :=
  1/4 * weylConst 1 (d.toNat-1) * kappaConst d ^ (1+((d.toNat:ℝ)-1)/2)
def surface (d : Dim) := coeff d * ((d.toNat:ℝ) / unitRadius d.toNat)

/-- Trial state from finitely many nearly optimal smooth Dirichlet orbitals. -/
def Trial (d : Dim) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ n : ℕ,
    energyAt d n - kappaConst d * n ≤
      aCost d * t^d.toNat - Riesz d t (kappaConst d) + 1 ∧
    ∀ θ : ℝ, 0 < θ → Riesz d t (kappaConst d) - 1 - (kappaConst d - θ)*n ≤ Riesz d t θ

def Expansion (d : Dim) : Prop :=
  (∀ θ : ℝ, 0 < θ → Tendsto (fun t : ℝ => Riesz d t θ / t^d.toNat) atTop (𝓝 (lead d θ))) ∧
  Tendsto (fun t : ℝ => (aCost d * t^d.toNat - Riesz d t (kappaConst d) + 1) /
    t^(d.toNat-1)) atTop (𝓝 (surface d))

def Bulk (d : Dim) : Prop :=
  lead d (kappaConst d) = aCost d ∧ HasDerivAt (lead d) (rhoStarConst d) (kappaConst d)

end Flat

end RoundDrop
