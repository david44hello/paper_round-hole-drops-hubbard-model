-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Fermions

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

def product (μ : Measure X) [SigmaFinite μ] (m : ℕ) : Measure (Fin m → X) :=
  Measure.pi (fun _ => μ)

def Antisymmetric (μ : Measure X) [SigmaFinite μ] (f : (Fin (n+1) → X) → H) : Prop :=
  ∀ i k : Fin (n+1), i ≠ k → ∀ᵐ x ∂product μ (n+1),
    f (x ∘ Equiv.swap i k) = -f x

/-- Partial trace on the chosen j-dimensional range, computed by contraction
in the first variable. Here j = n+1. -/
def inside (μ : Measure X) [SigmaFinite μ] (f : (Fin (n+1) → X) → H)
    (e : Fin (n+1) → Lp ℂ 2 μ) : ℝ :=
  (n+1 : ℝ) * ∑ i, ∫ y : Fin n → X,
    ‖∫ z, star (e i z) • f (Fin.cons z y) ∂μ‖ ^ 2 ∂product μ n

def expected (μ : Measure X) [SigmaFinite μ] (e : Fin (n+1) → Lp ℂ 2 μ) (χ : X → ℝ) :=
  ∑ i, ∫ z, χ z * ‖e i z‖ ^ 2 ∂μ

def probability (μ : Measure X) [SigmaFinite μ] (f : (Fin (n+1) → X) → H)
    (A : Set (Fin (n+1) → X)) : ℝ :=
  ∫ x in A, ‖f x‖ ^ 2 ∂product μ (n+1)

def rare (μ : Measure X) [SigmaFinite μ] (e : Fin (n+1) → Lp ℂ 2 μ) (χ : X → ℝ) (η : ℝ) :=
  {x : Fin (n+1) → X | η * (n+1 : ℝ) ≤ |(∑ i, χ (x i)) - expected μ e χ|}

/-- Lemma 7.2 on a σ-finite one-particle space with a Hilbert-valued wave
function. The event uses the full position law. -/
def Fluctuation (μ : Measure X) [SigmaFinite μ] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∀ (n : ℕ) (f : (Fin (n+1) → X) → H), MemLp f 2 (product μ (n+1)) →
    (∫ x, ‖f x‖ ^ 2 ∂product μ (n+1)) = 1 → Antisymmetric μ f →
    ∀ e : Fin (n+1) → Lp ℂ 2 μ, Orthonormal ℂ e →
    ∀ χ : X → ℝ, Measurable χ → (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
    ∀ η : ℝ, 0 < η → ∀ k : ℕ, 1 ≤ k →
      Real.sqrt (probability μ f (rare μ e χ η)) ≤
        Real.sqrt (((n+1:ℝ) - inside μ f e) / k) +
          (2*k + 2*Real.sqrt ((n+1:ℝ) * (k+1))) / (η*(n+1:ℝ))

end Fermions

end RoundDrop
