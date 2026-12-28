-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trials
public import HubbardRegion.Events
public import OptimalBalls.Defs

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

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
def area (d : Dim) := (OptimalBalls.perimeter (referenceBall d)).toReal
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
def trace := ∑' i, u.ν i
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

def localExcess (x : Space d) :=
  u.kineticAt x - kappaConst d * u.rho x + aCost d * u.occupied.indicator (fun _ => 1) x
def excess := ∫ x, u.localExcess x

end Orbitals

abbrev Wave (d : Dim) := Lp Spinor 2 (volume : Measure (Space d))

/-- Momentum is measured in cycles per unit length, so p = 2πξ.
Use the Plancherel transform on L², including for wave functions outside L¹. -/
def seaForm (p : Direction) (v : Wave d) : ℝ :=
  ∫ ξ in {ξ : Space d | OptimalBalls.kin ξ < kappaConst d},
    ‖pauliProject p ((𝓕 v : Wave d) ξ)‖ ^ 2

def wall (x : Space d) := min 1 (max (-(x (firstAxis d))) 0)

/-- The two summands of a cell are a compactly supported state and a cut-off
Fermi projection. The spin of the latter is p wherever its amplitude is positive. -/
structure Layer (d : Dim) where
  core : Orbitals d
  p : Direction
  ψ : Space d → ℝ

namespace Layer
variable (c : Layer d)

def gammaForm (v : Wave d) (h : MemLp (fun x => c.ψ x • v x) 2 volume) :=
  c.core.gammaForm v + seaForm c.p (h.toLp _)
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

lemma Valid.cut {c : Layer d} (hc : c.Valid) (v : Wave d) :
    MemLp (fun x => c.ψ x • v x) 2 volume := by
  obtain ⟨K, hk⟩ := hc.lip
  apply (Lp.memLp v).of_le (hk.continuous.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable v))
  filter_upwards with x
  change ‖c.ψ x • v x‖ ≤ ‖v x‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc.range x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc.range x).2

def IsCell (s : ℝ) : Prop :=
  c.Valid ∧ ∃ K : Set (Space d), IsCompact K ∧ K ⊆ OptimalBalls.cube d.toNat s ∧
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
def price (s : ℝ) := c.energyIn (OptimalBalls.cube d.toNat s) / (2*s)^(d.toNat - 1)
end Layer

def cellPrices (d : Dim) : Set ℝ :=
  {r | ∃ (c : Layer d) (s : ℝ), 1 ≤ s ∧ c.IsCell s ∧ c.price s = r}
def sigma (d : Dim) := sInf (cellPrices d)
def surfaceTerm (d : Dim) := sigma d * area d

end RoundDrop
