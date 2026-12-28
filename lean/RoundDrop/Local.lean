-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Core
public import HubbardRegion.Contact

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform Classical

variable {d : Dim} {j : ℕ}

/-- The two momentum multipliers in coordinates p = 2πξ. -/
def high (ξ : Space d) := Real.sqrt (max (OptimalBalls.kin ξ - kappaConst d) 0)
def low (ξ : Space d) := Real.sqrt (max (kappaConst d - OptimalBalls.kin ξ) 0)
def lowKernel (x : Space d) := 𝓕⁻ (fun ξ : Space d => (low ξ : ℂ)) x

def dAxis (a : Fin d.toNat) (f : Space d → ℝ) (x : Space d) :=
  fderiv ℝ f x (axis (d := d) a)

namespace Orbitals
variable (u : Orbitals d)

/-- A separate L² condition avoids interpreting the unbounded positive
frequency multiplier as a pointwise inverse Fourier integral. -/
def weighted (g : Space d → ℝ) (i : ℕ) (ξ : Space d) : Spinor :=
  if h : MemLp (u.G i) 2 volume then g ξ • (𝓕 (h.toLp _) : Wave d) ξ else 0

lemma weighted_eq (h : u.IsState) (g : Space d → ℝ) (i : ℕ) (ξ : Space d) :
    u.weighted g i ξ = g ξ • (𝓕 ((show MemLp (u.G i) 2 volume from (h.h1 i).1).toLp _) : Wave d) ξ := by
  unfold weighted
  rw [dite_eq_left (show MemLp (u.G i) 2 volume from (h.h1 i).1)]

def frequencyDensity (g : Space d → ℝ) (i : ℕ) (x : Space d) : ℝ :=
  if h : MemLp (u.weighted g i) 2 volume then
    ‖(𝓕⁻ (h.toLp _) : Wave d) x‖ ^ 2
  else 0

def D₁ (x : Space d) :=
  (∑' i, u.ν i * u.frequencyDensity high i x) +
    ((∫ y in u.occupied, ‖lowKernel (x-y)‖ ^ 2) -
      ∑' i, u.ν i * u.frequencyDensity low i x)

def D₂ (x : Space d) := ∑' i, u.ν i * ∑ a, ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2
def D₃ (x : Space d) :=
  ∫ z in {z : Space d | ∀ i, |z i| ≤ 1}, ‖u.magnet (x+z) - u.magnet x‖ ^ 2
def defects (x : Space d) := u.D₁ x + u.D₂ x + u.D₃ x
def defect (A : Set (Space d)) := ∫ x in A, u.defects x

def halfSlope (a : Fin d.toNat) (x : Space d) :=
  ∑' i, u.ν i * (⟪u.G i x, u.grad i a x⟫_ℂ).re
def localEnergy (f : Space d → ℝ) :=
  ∫ x, f x * u.localExcess x + ∑ a, dAxis a f x * u.halfSlope a x

def cutoffEnergy (φ : Space d → ℝ) :=
  ∫ x, (∑' i, u.ν i * ∑ a,
    let v := dAxis a φ x • u.G i x + φ x • u.grad i a x
    let w := u.P x v
    ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2) -
      kappaConst d * φ x ^ 2 * u.rho x + aCost d * φ x ^ 2 * u.occupied.indicator (fun _ => 1) x

def UnitBound (C : ℝ) := ∀ y : Space d, (∫ x in Metric.ball y 1, u.kineticAt x) ≤ C

def gradForm (a : Fin d.toNat) (v : Wave d) :=
  ∑' i, u.ν i * ‖∫ x, ⟪u.grad i a x, v x⟫_ℂ‖ ^ 2
end Orbitals

def seaGradForm (p : Direction) (a : Fin d.toNat) (v : Wave d) :=
  ∫ ξ in {ξ : Space d | OptimalBalls.kin ξ < kappaConst d},
    (2 * Real.pi * ξ a) ^ 2 * ‖pauliProject p ((𝓕 v : Wave d) ξ)‖ ^ 2

/-- Finite diagonal tests for a self-adjoint trace-class operator on a region.
The trace norm is the supremum of these sums of absolute values. -/
def DiagonalTest (B : Set (Space d)) (q : Wave d → ℝ) (t : ℝ) : Prop :=
  ∀ n : ℕ, ∀ e : Fin n → Wave d, Orthonormal ℂ e →
    (∀ i, ∀ᵐ x ∂volume, x ∉ B → e i x = 0) → (∑ i, |q (e i)|) ≤ t

def LocalDistance (u : Orbitals d) (B : Set (Space d))
    (q : Wave d → ℝ) (dq : Fin d.toNat → Wave d → ℝ) (η : ℝ) : Prop :=
  ∃ (t : ℝ) (b : Fin d.toNat → ℝ), t + ∑ i, b i ≤ η ∧
    DiagonalTest B (fun v => u.gammaForm v - q v) t ∧
    ∀ a, DiagonalTest B (fun v => u.gradForm a v - dq a v) (b a)

/-- Lemma 2.1. -/
def ExcessBound (d : Dim) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : Orbitals d, u.IsState →
    c * u.defect Set.univ ≤ u.excess

def tupleEnergy (F : Tuple d j) (f : Space d → ℝ) :=
  ∫ x, f x * (kineticDensity F x - kappaConst d * density F x +
      aCost d * (phase F).indicator (fun _ => 1) x) +
    ∑ a, dAxis a f x * ∑ i, (⟪F.value i x, F.grad i a x⟫_ℂ).re

def levelDensity (F : Tuple d j) (e : Fin j → ℝ) (x : Space d) :=
  (∑ i, (e i - kappaConst d) * ‖F.value i x‖ ^ 2) +
    aCost d * (phase F).indicator (fun _ => 1) x

/-- Lemma 2.2, for a minimizing tuple in an ordered eigenbasis. -/
def DensityIdentity (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
    (∀ᵐ x ∂volume, density F x ≤ C) ∧
    (∀ y : Space d, (∫ x in Metric.ball y 1, ∑ i, ∑ a, ‖F.grad i a x‖ ^ 2) ≤ C) ∧
    ∀ e : Fin j → ℝ, EigenTuple (whole d) F e → Monotone e →
      (∀ f : Space d → ℝ, (∃ K, LipschitzWith K f) →
        tupleEnergy F f = ∫ x, f x * levelDensity F e x) ∧
      (∀ᵐ x ∂volume, |levelDensity F e x| ≤ C * (phase F).indicator (fun _ => 1) x)

/-- Lemma 2.3, including the empty case. -/
def LocalRigidity (d : Dim) : Prop :=
  ∀ C w η : ℝ, 0 < C → 0 < w → 0 < η → ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
    ∀ u : Orbitals d, u.IsState → u.UnitBound C → ∀ x : Space d,
    u.defect (Metric.ball x r) ≤ δ →
      (volume (Metric.ball x r \ u.occupied) ≤ ENNReal.ofReal δ →
        ∃ p : Direction, ‖p‖ = 1 ∧
          (∫ y in Metric.ball x w, ‖u.magnet y - p‖ ^ 2) ≤ η ∧
          LocalDistance u (Metric.ball x w) (seaForm p) (seaGradForm p) η) ∧
      (volume (Metric.ball x r ∩ u.occupied) ≤ ENNReal.ofReal δ →
        LocalDistance u (Metric.ball x w) 0 0 η)

/-- Test families supported inside the unit ball, with uniformly bounded derivatives. -/
def TestFamily (d : Dim) (S : Set (Space d → ℝ)) : Prop :=
  (∃ K : Set (Space d), IsCompact K ∧ K ⊆ Metric.ball 0 1 ∧
    ∀ f ∈ S, ContDiff ℝ ∞ f ∧ tsupport f ⊆ K) ∧
    ∀ n : ℕ, ∃ C : ℝ, ∀ f ∈ S, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C

/-- Lemma 5.1. -/
def Localization (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∀ S : Set (Space d → ℝ), TestFamily d S →
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 2 ≤ L → ∀ u : Orbitals d, u.IsState →
      volume u.occupied ≤ ENNReal.ofReal (C₀ * L ^ d.toNat) →
      (∫ x, u.rho x + u.kineticAt x) ≤ C₀ * L ^ d.toNat →
      ∀ f ∈ S, let g := fun x => f (L⁻¹ • x)
      |u.localEnergy g - ∫ x, g x * (u.D₁ x - (1-alpha d) * u.D₂ x)| ≤
        C * L ^ (d.toNat - 2) * Real.log L

end RoundDrop
