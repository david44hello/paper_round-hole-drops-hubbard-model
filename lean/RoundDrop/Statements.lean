-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Core

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

def dropBall (d : Dim) (j : ℕ) (y : Space d) :=
  Metric.ball y (stretch d j * radius d)
def discrepancy (F : Tuple d j) (A : Set (Space d)) : ℝ :=
  ∫ x, |density F x - A.indicator (fun _ => rhoStarConst d) x|

def Shape (F : Tuple d j) (ζ : ℝ) : Prop :=
  ∃ y : Space d,
    HubbardRegion.support (whole d) F ⊆ Metric.ball y ((1+ζ) * (stretch d j * radius d)) ∧
    discrepancy F (dropBall d j y) ≤ ζ * j ∧
    volume (symmDiff (phase F) (dropBall d j y)) ≤ ENNReal.ofReal (ζ * j)

def TwoTerms (d : Dim) := Tendsto (normalized d) atTop (𝓝 (surfaceTerm d))

/-- Theorem 1.1. Convergence of the energy and three simultaneous shape
conclusions, with one center per minimizing tuple. -/
def RoundTheorem (d : Dim) : Prop :=
  0 < sigma d ∧ TwoTerms d ∧ ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j : ℕ in atTop,
    ∀ F : Tuple d j, Minimizes (whole d) F → Shape F ζ

def side (s : Sample) : Period :=
  ⟨s.L, by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne s.L))⟩

/-- Images of Euclidean balls in the quotient. The ambient product
metric on a tuple of circles would give cubes. -/
def torusBall (s : Sample) (y : Space d) (r : ℝ) :=
  (periodic d (side s)).cover '' Metric.ball y r

def sitePoint (d : Dim) (s : Sample) (x : Sites d s) : Torus d (side s) :=
  fun i => ((x i).val : ℝ)

open Classical in
def numberIn (d : Dim) (s : Sample) (X : Finset (Sites d s)) (B : Set (Torus d (side s))) : ℝ :=
  ((X.filter (fun x => sitePoint d s x ∈ B)).card : ℝ)

def Good (d : Dim) (s : Sample) (j : ℕ) (ζ : ℝ) (X : Finset (Sites d s)) : Prop :=
  let r := stretch d j * radius d * s.R d
  X.card = j ∧ ∃ y : Space d,
    (∀ x ∈ X, sitePoint d s x ∈ torusBall s y ((1+ζ) * r)) ∧
    ∀ (z : Space d) (t : ℝ), 0 < t →
      |numberIn d s X (torusBall s z t) - rhoStarConst d / s.R d ^ d.toNat *
        ((periodic d (side s)).vol.real (torusBall s y r ∩ torusBall s z t))| ≤ ζ * j

open Classical in
def ballProbability (d : Dim) (s : Sample) (j : ℕ) (ζ : ℝ) (ρ : Operators d s) : ℝ :=
  ∑ S : Occupation d s, if NoDouble S ∧ Good d s j ζ (emptySites S) then basisProb ρ S else 0

def ProjectedDrop (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    j ≤ torusSites d s.L → ∀ ρ : Operators d s,
      IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ →
      1 - ζ ≤ ballProbability d s j ζ ρ

def HubbardDrop (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    (torusSites d s.L : ℝ) ≤ ε * s.U ^ 2 / s.R d ^ 2 →
    ∀ ρ : Operators d s, Ground .hubbard d j s ρ →
      1 - ζ ≤ ballProbability d s j ζ ρ

/-- The same constant is a witness for all three parts of the earlier
size theorem and for the position bounds. -/
def SizeConstant (d : Dim) (C : ℝ) : Prop :=
  0 < C ∧ ContinuumSize d C ∧
    ∀ j : ℕ, 1 ≤ j → ∀ ζ : ℝ, 0 < ζ → ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧
      ProjectedSize d C j ζ R₀ ε ∧ HubbardSize d C j ζ R₀ ε

/-- Theorem 1.2. First choose the accuracy, then j sufficiently large,
then the two thresholds. The volume condition applies only to the Hubbard model. -/
def HolesTheorem (d : Dim) : Prop :=
  SizeResult d ∧ ∀ C : ℝ, SizeConstant d C → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j : ℕ in atTop,
    ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧
      ProjectedDrop d C j ζ R₀ ε ∧ HubbardDrop d C j ζ R₀ ε

def FixedIncrement (d : Dim) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Tendsto (fun j : ℕ => energyAt d (j+k) - energyAt d j) atTop (𝓝 (kappaConst d * k))

def UniformMerger (d : Dim) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    ∀ k : ℕ, ζ * j ≤ (k : ℝ) → k ≤ j →
      |energyAt d j + energyAt d k - energyAt d (j+k) -
        surfaceTerm d * (surfaceScale d j + surfaceScale d k - surfaceScale d (j+k))| ≤
        ε * surfaceScale d j

/-- Corollary 1.3. The two limits have different ranges of k. -/
def Binding (d : Dim) : Prop := FixedIncrement d ∧ UniformMerger d

end RoundDrop
