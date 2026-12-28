-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SplicePatch

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

def direction (v : Direction) : Direction := ‖v‖⁻¹ • v

def Smoothed (u : Orbitals d) (m : Space d → Direction) (C : ℝ) : Prop :=
  (∃ K, LipschitzWith K m) ∧ (∀ x, ‖m x‖ ≤ 1) ∧
    ∀ᵐ x ∂volume, ‖m x - u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ C * u.D₃ x

/-- Local contraction of the old spinors. Only the derivative applied
to the original occupied line is needed. -/
structure MaskData (Q : Window d) (u : Orbitals d) (m : Space d → Direction)
    (w B : ℝ) (M : Space d → Line) : Prop where
  lip : ∃ K, LipschitzWith K M
  contraction : ∀ x, ‖M x‖ ≤ 1
  keep : ∀ x, 3*w < Q.depth x → M x = ContinuousLinearMap.id ℂ Spinor
  aligned : ∀ x, w < Q.depth x → Q.depth x < 2*w → 1/2 < ‖m x‖ →
    ∀ z, line (direction (m x)) (M x z) = M x z
  loss : ∀ᵐ x ∂volume, x ∈ turnZone Q w →
    ∀ v, u.P x v = v → ‖v‖^2 ≤ ‖M x v‖^2 + (1/w^2 + B*u.D₃ x)*‖v‖^2
  speed : ∀ᵐ x ∂volume, x ∈ turnZone Q w →
    (1+w^2)*speedSq M x (localLine u x) ≤ B*u.D₃ x

def Mask (d : Dim) : Prop :=
  ∀ (θ : Cutoff) (C : ℝ), 0 < C → ∀ w : ℝ, 1 ≤ w →
    ∃ B : ℝ, 0 < B ∧ ∀ (Q : Window d) (u : Orbitals d) (m : Space d → Direction),
      u.IsState → Smoothed u m C → ∃ M, MaskData Q u m w B M

end RoundDrop.Splice
