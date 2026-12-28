-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted model and perimeter definitions. See NOTICE.
module

public import RoundDrop.Proofs

@[expose] public section
noncomputable section

namespace RoundResults

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Period Spinor Torus Field Geometry Ground Operators Sites Occupation
  Sample support axis phase density project gram RankOne clusterProbability Direction)
open scoped ENNReal InnerProductSpace ContDiff

local instance two_lower : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
local instance four_lower : Nat.AtLeastTwo (3 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 3

def whole (d : Dim) : Geometry d (Space d) := ⟨volume, id⟩

def periodic (d : Dim) (l : Period) : Geometry d (Torus d l) where
  vol := Measure.pi (fun _ : Fin d.toNat => (volume : Measure (AddCircle l.val)))
  cover x i := (x i : AddCircle l.val)

/-- Difference of Green values at zero and at twice the first unit vector.
In dimension three the denominator is the discrete Laplacian symbol. -/
def gamma (d : Dim) : ℝ :=
  Dim.casesOn (motive := fun _ => ℝ) d (1 - 2 / Real.pi) (
    ∫ t : UnitAddTorus (Fin 3),
      2 * (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) t : ℂ).im ^ 2 /
        ∑ i : Fin 3, ‖(UnitAddTorus.mFourier (Pi.single i (1 : ℤ)) t : ℂ) - 1‖ ^ 2)

def alpha (d : Dim) := (1 - gamma d) / (1 + gamma d)

variable {d : Dim} {X : Type} [MeasurableSpace X] {j : ℕ}

/-- A weak derivative on the cover, tested against every smooth compactly
supported scalar function. We require local integrability here and impose L² on the base in H1. -/
def WeakPartial (v : Space d) (f g : Space d → Spinor) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • g x) = -(∫ x, (fderiv ℝ φ x v) • f x)

def H1 (D : Geometry d X) (f : X → Spinor) (g : Fin d.toNat → X → Spinor) : Prop :=
  MemLp f 2 D.vol ∧ ∀ a, MemLp (g a) 2 D.vol ∧
    WeakPartial (axis (d := d) a) (f ∘ D.cover) (g a ∘ D.cover)

def kineticDensity (F : Field d X j) (x : X) : ℝ :=
  ∑ i, ∑ a,
    let v := F.grad i a x
    let w := project F x v
    ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2

def kinetic (D : Geometry d X) (F : Field d X j) : ℝ :=
  ∫ x in phase F, kineticDensity F x ∂D.vol

def Admissible (D : Geometry d X) (F : Field d X j) : Prop :=
  (∀ i, H1 D (F.value i) (F.grad i)) ∧ gram D F = 1 ∧ RankOne D F

/-- Restrict the real-valued infimum to finite-energy competitors. -/
def Competitor (D : Geometry d X) (F : Field d X j) : Prop :=
  Admissible D F ∧ D.vol (phase F) ≠ ⊤ ∧ IntegrableOn (kineticDensity F) (phase F) D.vol

def energy (D : Geometry d X) (F : Field d X j) : ℝ :=
  kinetic D F + exchangeDensity d.toNat * (D.vol (phase F)).toReal

def cost (D : Geometry d X) (j : ℕ) : ℝ :=
  sInf {r | ∃ F : Field d X j, Competitor D F ∧ energy D F = r}

def Minimizes (D : Geometry d X) (F : Field d X j) : Prop :=
  Competitor D F ∧ energy D F = cost D j

def spanScale (d : Dim) (C : ℝ) (j : ℕ) := C * (j : ℝ) ^ (1 / d.toReal)

def VolumeEstimate (d : Dim) (C : ℝ) (j : ℕ) (v : ℝ≥0∞) : Prop :=
  v ≠ ⊤ ∧ |v.toReal - (rhoStarConst d)⁻¹ * j| ≤ C * (j : ℝ) ^ (1 - 1 / (2 * d.toReal))

def InCube {d : Dim} {l : Period} (A : Set (Torus d l)) (w : ℝ) : Prop :=
  ∃ y : Torus d l, ∀ x ∈ A, ∀ a, dist (x a) (y a) ≤ w / 2

def ContinuumSize (d : Dim) (C : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (∀ F : Field d (Space d) j, Minimizes (whole d) F →
      (∃ y : Space d, ∀ x ∈ support (whole d) F, ∀ a,
        |x a - y a| ≤ spanScale d C j / 8) ∧
      VolumeEstimate d C j (volume (support (whole d) F))) ∧
    ∀ l : Period, spanScale d C j ≤ l.val →
      cost (periodic d l) j = cost (whole d) j ∧
      ∀ F : Field d (Torus d l) j, Minimizes (periodic d l) F →
        InCube (d := d) (l := l) (support (periodic d l) F) (spanScale d C j / 4) ∧
        VolumeEstimate d C j ((periodic d l).vol (support (periodic d l) F))

def ProjectedSize (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    j ≤ torusSites d s.L → ∀ ρ : Operators d s,
      IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ →
      1 - ζ ≤ clusterProbability d s (spanScale d C j * s.R d / 2) ρ

def HubbardSize (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    (torusSites d s.L : ℝ) ≤ ε * s.U ^ 2 / s.R d ^ 2 →
    ∀ ρ : Operators d s, Ground .hubbard d j s ρ →
      1 - ζ ≤ clusterProbability d s (spanScale d C j * s.R d / 2) ρ

def SizeResult (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ContinuumSize d C ∧
    ∀ j : ℕ, 1 ≤ j → ∀ ζ : ℝ, 0 < ζ → ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧
      ProjectedSize d C j ζ R₀ ε ∧ HubbardSize d C j ζ R₀ ε

def pauliProject (n : Direction) (z : Spinor) : Spinor :=
  WithLp.toLp 2 (Matrix.mulVec
    (((1/2 : ℂ)) • (1 + ∑ a, (n a : ℂ) • pauli a)) z.ofLp)

end RoundResults

namespace RoundResults.Variation
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section Calculus

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative `∂_i u (x)`. -/
def pd (i : Fin d) (u : E d → F) (x : E d) : F := fderiv ℝ u x (EuclideanSpace.single i 1)

end Calculus

/-- The divergence of a vector field. -/
def divergence {d : ℕ} (φ : E d → E d) (x : E d) : ℝ := ∑ i, pd i φ x i

/-- De Giorgi's perimeter, `sup ∫_A div φ` over `C^1` vector fields with compact support and `|φ| ≤ 1`. -/
def perimeter {d : ℕ} (A : Set (E d)) : ℝ≥0∞ :=
  ⨆ φ : {φ : E d → E d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1},
    ENNReal.ofReal (∫ x in A, divergence φ.1 x)

/-- The cube `(-S,S)^d`. -/
def cube (d : ℕ) (S : ℝ) : Set (E d) := {x | ∀ i, |x i| < S}

end RoundResults.Variation

namespace RoundResults

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Period Spinor Torus Field Geometry Ground Operators Sites Occupation
  Sample support axis phase density project gram RankOne clusterProbability Direction)
open scoped ENNReal InnerProductSpace ContDiff

local instance cell_two : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
open scoped FourierTransform Classical

abbrev Tuple (d : Dim) (j : ℕ) := HubbardRegion.Field d (Space d) j
abbrev energyAt (d : Dim) := cost (whole d)
abbrev aCost (d : Dim) := exchangeDensity d.toNat
def stretch (d : Dim) (j : ℕ) := (j : ℝ) ^ (1 / d.toReal)
def power (d : Dim) := 1 - 1 / d.toReal
def surfaceScale (d : Dim) (j : ℕ) := (j : ℝ) ^ power d
def normalized (d : Dim) (j : ℕ) :=
  (energyAt d j - kappaConst d * j) / surfaceScale d j

def radius (d : Dim) : ℝ :=
  ((rhoStarConst d)⁻¹ / volume.real (Metric.ball (0 : Space d) 1)) ^ (1 / d.toReal)
def referenceBall (d : Dim) := Metric.ball (0 : Space d) (radius d)
def area (d : Dim) := (Variation.perimeter (referenceBall d)).toReal
def firstAxis (d : Dim) : Fin d.toNat := ⟨0, by cases d <;> decide⟩

variable {d : Dim}

/-- A countable spectral expansion padded with zero weights for finite rank. -/
structure Orbitals (d : Dim) where
  ν : ℕ → ℝ
  G : ℕ → Space d → Spinor
  grad : ℕ → Fin d.toNat → Space d → Spinor
  spin : Space d → Direction

namespace Orbitals
variable (u : Orbitals d)

def rho (x : Space d) := ∑' i, u.ν i * ‖u.G i x‖ ^ 2
def occupied : Set (Space d) := {x | 0 < u.rho x}
def P (x : Space d) (v : Spinor) :=
  if x ∈ u.occupied then pauliProject (u.spin x) v else 0
def magnet (x : Space d) := u.occupied.indicator u.spin x

def traceH1 (i : ℕ) :=
  u.ν i * (1 + ∑ b, ∫ x, ‖u.grad i b x‖ ^ 2)
def kineticAt (x : Space d) := ∑' i, u.ν i * ∑ b,
  let v := u.grad i b x
  let w := u.P x v
  ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2
def gammaForm (v : Space d → Spinor) :=
  ∑' i, u.ν i * ‖∫ x, ⟪u.G i x, v x⟫_ℂ‖ ^ 2

/-- The state in Section 2.1. Outside its occupied region the projection is zero. -/
structure IsState : Prop where
  weights : ∀ i, u.ν i ∈ Set.Icc (0:ℝ) 1
  h1 : ∀ i, H1 (whole d) (u.G i) (u.grad i)
  gram : ∀ i k, 0 < u.ν i → 0 < u.ν k →
    (∫ x, ⟪u.G i x, u.G k x⟫_ℂ) = if i = k then 1 else 0
  finite : Summable u.traceH1
  bounded : ∃ C : ℝ, ∀ᵐ x ∂volume, u.rho x ≤ C
  compact : ∃ R : ℝ, ∀ᵐ x ∂volume, x ∈ u.occupied → ‖x‖ ≤ R
  measurable : AEStronglyMeasurable u.magnet volume
  unit : ∀ᵐ x ∂volume, x ∈ u.occupied → ‖u.spin x‖ = 1
  aligned : ∀ i, 0 < u.ν i → ∀ᵐ x ∂volume, u.P x (u.G i x) = u.G i x

end Orbitals

def wall (x : Space d) := min 1 (max (-(x (firstAxis d))) 0)

/-- The two summands of a cell are a compactly supported state and a cut-off
Fermi projection. The spin of the latter is p wherever its amplitude is positive. -/
structure Layer (d : Dim) where
  core : Orbitals d
  p : Direction
  ψ : Space d → ℝ

namespace Layer
variable (c : Layer d)

def occupied := c.core.occupied ∪ {x | c.ψ x ≠ 0}
def spin (x : Space d) := if c.ψ x ≠ 0 then c.p else c.core.spin x
def P (x : Space d) (v : Spinor) :=
  if x ∈ c.occupied then pauliProject (c.spin x) v else 0

def dominance : Prop :=
  ∀ v : Space d → Spinor, MemLp v 2 volume →
    c.core.gammaForm v ≤ ∫ x, (1 - c.ψ x ^ 2) * ‖c.P x (v x)‖ ^ 2

structure Valid : Prop where
  state : c.core.IsState
  unit : ‖c.p‖ = 1
  lip : ∃ K, LipschitzWith K c.ψ
  range : ∀ x, c.ψ x ∈ Set.Icc (0:ℝ) 1
  overlap : ∀ᵐ x ∂volume, x ∈ c.core.occupied → c.ψ x ≠ 0 → c.core.spin x = c.p
  bound : c.dominance

def IsCell (s : ℝ) : Prop :=
  c.Valid ∧ ∃ K : Set (Space d), IsCompact K ∧ K ⊆ Variation.cube d.toNat s ∧
    (∀ᵐ x ∂volume, x ∉ K → x ∉ c.core.occupied) ∧ ∀ x ∉ K, c.ψ x = wall x

/-- The kinetic energy of the cut-off sea includes its gradient term.
The bulk energy density of the uncut sea is κρ* − a. -/
def rho (x : Space d) := c.core.rho x + rhoStarConst d * c.ψ x ^ 2
def kineticAt (x : Space d) :=
  c.core.kineticAt x + rhoStarConst d * ‖fderiv ℝ c.ψ x‖ ^ 2 +
    (kappaConst d * rhoStarConst d - aCost d) * c.ψ x ^ 2
def energyIn (Q : Set (Space d)) :=
  ∫ x in Q, c.kineticAt x - kappaConst d * c.rho x +
    aCost d * c.occupied.indicator (fun _ => 1) x
def price (s : ℝ) := c.energyIn (Variation.cube d.toNat s) / (2*s)^(d.toNat - 1)
end Layer

def cellPrices (d : Dim) : Set ℝ :=
  {r | ∃ (c : Layer d) (s : ℝ), 1 ≤ s ∧ c.IsCell s ∧ c.price s = r}
def sigma (d : Dim) := sInf (cellPrices d)
def surfaceTerm (d : Dim) := sigma d * area d

end RoundResults

namespace RoundResults

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Period Spinor Torus Field Geometry Ground Operators Sites Occupation
  Sample support axis phase density project gram RankOne clusterProbability Direction)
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

/-- Theorem 1.2. First choose the accuracy ζ > 0, then j sufficiently large,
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

end RoundResults

namespace RoundResults
open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Period Spinor Torus Field Geometry Ground Operators Sites Occupation
  Sample support axis phase density project gram RankOne clusterProbability Direction)
open scoped ENNReal InnerProductSpace ContDiff
variable {d : Dim}

local instance geom_two : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1

def Profile (d : Dim) (E : Set (Space d)) : Prop :=
  MeasurableSet E ∧ volume E = ENNReal.ofReal (rhoStarConst d)⁻¹ ∧ Variation.perimeter E ≠ ⊤

/-- Isoperimetry and uniqueness up to translation, only at the prescribed volume.
The perimeter here and throughout is total variation of the indicator. -/
def Isoperimetry (d : Dim) : Prop :=
  ∀ E : Set (Space d), Profile d E →
    area d ≤ (Variation.perimeter E).toReal ∧
    ((Variation.perimeter E).toReal = area d →
      ∃ y : Space d, E =ᵐ[volume] Metric.ball y (radius d))

/-- The perimeter measure is determined by the total variations on open
sets. De Giorgi's structure theorem identifies it with surface measure on
the reduced boundary. -/
def PerimeterMeasure (E : Set (Space d)) (β : Measure (Space d)) : Prop :=
  IsFiniteMeasure β ∧ β Set.univ = Variation.perimeter E ∧
    ∀ U : Set (Space d), IsOpen U →
      β U = ⨆ φ : {φ : Space d → Space d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1},
          ENNReal.ofReal (∫ x in E, Variation.divergence φ.1 x)

abbrev Axes (d : Dim) := Space d ≃ₗᵢ[ℝ] Space d

def box (x : Space d) (U : Axes d) (s : ℝ) :=
  {y | ∀ i, |U.symm (y-x) i| < s}

def half (x : Space d) (U : Axes d) :=
  {y | U.symm (y-x) (firstAxis d) < 0}

/-- Tangent half-spaces and perimeter densities of oriented cubes. -/
def Tangent (E : Set (Space d)) (β : Measure (Space d)) (x : Space d) : Prop :=
  ∃ U : Axes d,
    Tendsto (fun s => volume.real (box x U s ∩ symmDiff E (half x U)) / s ^ d.toNat)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => β.real (box x U s) / s ^ (d.toNat - 1))
      (𝓝[>] 0) (𝓝 (2 ^ (d.toNat - 1)))

/-- The tangent and density conclusions of De Giorgi's theorem for sets
of finite perimeter at the prescribed volume. -/
def DeGiorgi (d : Dim) : Prop :=
  ∀ E, Profile d E → ∀ β, PerimeterMeasure E β → ∀ᵐ x ∂β, Tangent E β x

end RoundResults
