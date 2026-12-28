-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Local
public import RoundDrop.SpinFrameSea

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform

namespace Texture
variable {d : Dim}

structure Patches (d : Dim) where
  D : Set (Space d)
  n : Space d → Direction
  θ : ℕ → Space d → ℝ

variable (p : Patches d)
def patch (i : ℕ) := p.D ∩ tsupport (p.θ i)

structure Valid : Prop where
  domain : IsOpen p.D
  unit : ∀ x ∈ p.D, ‖p.n x‖ = 1
  regular : ∃ K, LipschitzOnWith K p.n p.D
  lip : ∀ i, ∃ K, LipschitzWith K (p.θ i)
  finite : ∀ x ∈ p.D, ∃ V ∈ 𝓝 x, ∃ I : Finset ℕ, ∀ y ∈ V, ∀ i ∉ I, p.θ i y = 0
  partition : ∀ x ∈ p.D, (∑' i, p.θ i x ^ 2) = 1
  oscillation : ∀ i, ∀ x ∈ patch p i, ∀ y ∈ patch p i, ‖p.n x - p.n y‖ ≤ 1

abbrev SpinFrames (d : Dim) := ℕ → Space d → Spinor

def Aligned (χ : SpinFrames d) : Prop :=
  ∀ i, (∃ K, LipschitzOnWith K (χ i) (patch p i)) ∧
    (∀ x ∉ patch p i, χ i x = 0) ∧
    (∀ x ∈ patch p i, ‖χ i x‖ = 1 ∧ ∀ v, pauliProject (p.n x) v = ⟪χ i x,v⟫_ℂ • χ i x) ∧
    (∀ x ∈ patch p i, ∀ y ∈ patch p i, p.n x = p.n y → χ i x = χ i y)

def envelope (χ : SpinFrames d) (ψ : Space d → ℝ) (i : ℕ) (x : Space d) :=
  (ψ x * p.θ i x) • χ i x

/-- Quadratic forms of the individual terms, tested on compactly supported
continuous spinors. The Fourier transform is scalar here. -/
def term (χ : SpinFrames d) (v : Space d → Spinor) (i : ℕ) :=
  ∫ ξ in {ξ : Space d | OptimalBalls.kin ξ < kappaConst d},
    ‖𝓕 (fun x => (p.θ i x : ℂ) * ⟪χ i x, v x⟫_ℂ) ξ‖ ^ 2

def Contractive (χ : SpinFrames d) : Prop :=
  ∀ v : Space d → Spinor, Continuous v → HasCompactSupport v →
    Summable (term p χ v) ∧ 0 ≤ ∑' i, term p χ v i ∧
      (∑' i, term p χ v i) ≤ ∫ x in p.D, ‖pauliProject (p.n x) (v x)‖ ^ 2

/-- Integrate the anisotropic kinetic energy of the modulated plane waves
in physical momentum p, with Lebesgue measure divided by (2π)^d. -/
def kinetic (χ : SpinFrames d) (ψ : Space d → ℝ) (x : Space d) :=
  ∑' i, ∫ q in SpinFrame.fermiBall d (kappaConst d),
    SpinFrame.pauliKineticDensity d (p.n x) (SpinFrame.seaWave (envelope p χ ψ i) q) x
      ∂(HubbardPlane.momMeasure d.toNat)

def density (χ : SpinFrames d) (ψ : Space d → ℝ) (x : Space d) :=
  ∑' i, rhoStarConst d * ‖envelope p χ ψ i x‖ ^ 2

def Energy (χ : SpinFrames d) (C : ℝ) :=
  ∀ ψ : Space d → ℝ, (∃ K, LipschitzWith K ψ) → (∀ x, ψ x ∈ Set.Icc (0:ℝ) 1) →
    tsupport ψ ⊆ p.D → ∀ᵐ x ∂volume,
      density p χ ψ x = rhoStarConst d * ψ x ^ 2 ∧
      kinetic p χ ψ x - kappaConst d * density p χ ψ x + aCost d * ψ x ^ 2 ≤
        C * (SpinFrame.gradSq ψ x + ψ x ^ 2 * (∑ a, ‖fderiv ℝ p.n x (axis a)‖ ^ 2) +
          ψ x ^ 2 * ∑' i, SpinFrame.gradSq (p.θ i) x)

/-- Lemma 3.1. A countable patch family suffices on second countable space. -/
def SlowSea (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : Patches d, Valid p →
    ∃ χ : SpinFrames d, Aligned p χ ∧ Contractive p χ ∧ Energy p χ C

end Texture

end RoundDrop
