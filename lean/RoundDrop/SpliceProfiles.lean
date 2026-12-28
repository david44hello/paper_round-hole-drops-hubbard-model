-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceMask

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open HubbardSurface.Sec1
open scoped Classical
variable {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d} {w : ℝ}
  {G : Frame d Coeff} {K : NNReal}

/-- Only the last summand is charged on the exterior wall. -/
def wallSet (Q : Window d) (e : Exterior) (w : ℝ) :=
  if e = .half then wallZone Q w else ∅

def mismatch (Q : Window d) (e : Exterior) (u : Orbitals d) :=
  rim Q ∩ symmDiff u.occupied (Q.target e)

def flag (S : Set (Space d)) (x : Space d) := S.indicator (fun _ => (1:ℝ)) x

def basic (Q : Window d) (e : Exterior) (u : Orbitals d) (w : ℝ) (x : Space d) :=
  flag (shell Q w) x / w^2 + flag (mismatch Q e u) x + flag (wallSet Q e w) x

/-- A spinor turning toward the reference spinor in the layer 0 < depth < w.
It may lose norm near the antipodal direction. -/
structure TurnData (Q : Window d) (u : Orbitals d) (m : Space d → Direction)
    (p : Direction) (w C B : ℝ) (r : Space d → Spinor) : Prop where
  lip : ∃ L, LipschitzWith L r
  bound : ∀ x, ‖r x‖ ≤ 1
  outside : ∀ x, Q.depth x ≤ 0 → r x = SpinFrame.baseSpinor p
  aligned : ∀ x, w < Q.depth x → 1/2 < ‖m x‖ →
    line (direction (m x)) (r x) = r x
  unit : ∀ x, 1 - ‖m x‖ ≤ 1/w → 4/w < ‖m x + p‖ → ‖r x‖ = 1
  speed : ∀ᵐ x ∂volume, x ∈ shell Q w →
    SpinFrame.gradSq r x ≤ C / w^2 + B * u.D₃ x

def Turn (d : Dim) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 1 ≤ w →
    ∃ B : ℝ, 0 < B ∧ ∀ (Q : Window d) (u : Orbitals d) (m : Space d → Direction)
      (p : Direction), u.IsState → Smoothed u m D → ‖p‖ = 1 →
      ∃ r, TurnData Q u m p w C B r

/-- The real amplitude a is the compact part of the added sea. The spinor
envelope is a times r. ψ is the remaining exterior sea. -/
structure ScalarData (θ : Cutoff) (Q : Window d) (e : Exterior) (u : Orbitals d)
    (m : Space d → Direction) (w C B : ℝ) (a ψ : Space d → ℝ) : Prop where
  lipA : ∃ L, LipschitzWith L a
  lip : ∃ L, LipschitzWith L ψ
  compact : HasCompactSupport a
  rangeA : ∀ x, a x ∈ Set.Icc (0:ℝ) 1
  range : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1
  budget : ∀ x, Q.cut θ w x ^ 2 + a x^2 + ψ x ^ 2 ≤ 1
  outer : ∀ x, Q.depth x ≤ -w → a x = 0
  inner : ∀ x, -w/2 ≤ Q.depth x → ψ x = 0
  tail : ∀ x, Q.depth x ≤ -w → ψ x = Q.tail e x
  active : ∀ x, 0 < Q.depth x → a x ≠ 0 → 1/2 < ‖m x‖
  speed : ∀ᵐ x ∂volume, x ∈ Q.inside w →
    SpinFrame.gradSq a x + ‖fderiv ℝ ψ x‖^2 ≤
      C * basic Q e u w x + B * (buffer Q w).indicator u.D₃ x
  cover : ∀ᵐ x ∂volume, x ∈ Q.inside w →
    ((Q.cut θ w x ≠ 0 ∧ x ∈ u.occupied) ∨ a x ≠ 0 ∨ ψ x ≠ 0) →
    1 - Q.cut θ w x ^ 2 * flag u.occupied x - a x^2 - ψ x^2 ≤
      C * basic Q e u w x + B * (buffer Q w).indicator u.D₃ x

def Amplitudes (d : Dim) : Prop :=
  ∀ (θ : Cutoff) (D : ℝ), 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 1 ≤ w →
    ∃ B : ℝ, 0 < B ∧ ∀ (Q : Window d) (e : Exterior) (u : Orbitals d)
      (m : Space d → Direction), 32*w^2 ≤ Q.s → u.IsState → Smoothed u m D →
      ∃ a ψ, ScalarData θ Q e u m w C B a ψ

/-- Algebraic and measurable gluing of the three ingredients. -/
def Match (d : Dim) : Prop :=
  ∀ (θ : Cutoff) (Q : Window d) (e : Exterior) (u : Orbitals d) (w : ℝ)
    (p : Direction) (m : Space d → Direction) (M : Space d → Line)
    (r : Space d → Spinor) (a ψ : Space d → ℝ) (B C R T V : ℝ),
    1 ≤ w → u.IsState → ‖p‖ = 1 → MaskData Q u m w B M →
    TurnData Q u m p w C R r → ScalarData θ Q e u m w T V a ψ →
    ∃ P : Plan θ Q e u w, P.M = M ∧ P.b = (fun x => a x • r x) ∧ P.ψ = ψ ∧ P.p = p

end RoundDrop.Splice
