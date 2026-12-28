-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Local
public import RoundDrop.Profile

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

/-- Spectral expansion of the projection onto the minimizing tuple with
its given orthonormal basis. Extra entries carry zero weight. -/
def Represents (F : Tuple d j) (u : Orbitals d) : Prop :=
  u.IsState ∧ (∀ i, u.ν i = if i < j then 1 else 0) ∧
    (∀ i : Fin j, u.G i.val = F.value i ∧ u.grad i.val = F.grad i) ∧
    (∀ᵐ x ∂volume, u.P x = project F x)

def pushed (g : Space d → ℝ) (b : Space d) (n : ℕ) : Measure (Space d) :=
  ENNReal.ofReal (surfaceScale d n)⁻¹ •
    (volume.withDensity (fun x => ENNReal.ofReal (g x))).map
      (fun x => (stretch d n)⁻¹ • (x-b))

def vague (μ : ℕ → Measure (Space d)) (ν : Measure (Space d)) : Prop :=
  IsFiniteMeasure ν ∧ ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i => ∫ x, f x ∂μ i) atTop (𝓝 (∫ x, f x ∂ν))

/-- The perimeter measure is determined by the total variations on open
sets. De Giorgi's structure theorem identifies it with surface measure on
the reduced boundary. -/
def PerimeterMeasure (E : Set (Space d)) (β : Measure (Space d)) : Prop :=
  IsFiniteMeasure β ∧ β Set.univ = OptimalBalls.perimeter E ∧
    ∀ U : Set (Space d), IsOpen U →
      β U = ⨆ φ : {φ : Space d → Space d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1},
          ENNReal.ofReal (∫ x in E, OptimalBalls.divergence φ.1 x)

/-- The signed limit is written as a difference of two finite measures,
with the negative term moved to the right in the domination inequality. -/
structure LimitData (d : Dim) where
  E : Set (Space d)
  β : Measure (Space d)
  μ₁ : Measure (Space d)
  μ₂ : Measure (Space d)
  μ₃ : Measure (Space d)

namespace LimitData
variable (p : LimitData d)

def Dominates : Prop :=
  ∀ A : Set (Space d), MeasurableSet A →
    sigma d * p.β.real A ≤ p.μ₁.real A - (1-alpha d) * p.μ₂.real A

def action (f : Space d → ℝ) :=
  (∫ x, f x ∂p.μ₁) - (1-alpha d) * ∫ x, f x ∂p.μ₂

def Convergence (N : ℕ → ℕ) (F : ∀ i, Tuple d (N i)) (b : ℕ → Space d)
    (u : ℕ → Orbitals d) : Prop :=
  Tendsto (fun i => volume (symmDiff (scaledPhase (F i) (b i)) p.E)) atTop (𝓝 0) ∧
  vague (fun i => pushed (u i).D₁ (b i) (N i)) p.μ₁ ∧
  vague (fun i => pushed (u i).D₂ (b i) (N i)) p.μ₂ ∧
  vague (fun i => pushed (u i).D₃ (b i) (N i)) p.μ₃ ∧
  ∀ f : Space d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    Tendsto (fun i => (u i).localEnergy
      (fun x => f ((stretch d (N i))⁻¹ • (x - b i))) / surfaceScale d (N i))
        atTop (𝓝 (p.action f))

end LimitData

/-- Proposition 5.2 after translations by b, without preselecting a center. -/
def Lower (d : Dim) : Prop :=
  ∀ (N : ℕ → ℕ) (F : ∀ i, Tuple d (N i)), Tendsto N atTop atTop →
    (∀ i, 1 ≤ N i) → (∀ i, Minimizes (whole d) (F i)) →
    ∃ (k : ℕ → ℕ) (b : ℕ → Space d) (u : ℕ → Orbitals d) (p : LimitData d),
      StrictMono k ∧ (∀ i, Represents (F (k i)) (u i)) ∧
      Profile d p.E ∧ PerimeterMeasure p.E p.β ∧
      p.Convergence (N ∘ k) (fun i => F (k i)) b u ∧ p.Dominates ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
        sigma d * (OptimalBalls.perimeter p.E).toReal ≤ normalized d (N (k i)) + ε

theorem lower_profile (hl : Lower d) : LowerProfile d := by
  intro N F ht hn hf
  obtain ⟨k,b,u,p,hk,_,hE,_,hc,_,he⟩ := hl N F ht hn hf
  exact ⟨k,b,p.E,hk,hE,hc.1,he⟩

end RoundDrop
