-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Join

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

/-- Choose a base direction away from the antipodal directions of most
points of the shell. A separated finite grid in a hemisphere suffices. -/
def Choice (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ), 1 ≤ w →
    ∀ A : Set (Space d), MeasurableSet A → volume A ≠ ⊤ →
    ∀ m : Space d → Direction, Measurable m →
      ∃ p : Direction, ‖p‖ = 1 ∧
        volume.real {x ∈ A | ‖m x + p‖ ≤ 4/w} ≤ C * (volume.real A / w^2)

/-- Local averaging of the zero-extended magnetization. The pointwise
cost estimate is needed only almost everywhere. -/
def Smoothing (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : Orbitals d, u.IsState →
    ∃ m : Space d → Direction, (∃ K, LipschitzWith K m) ∧ (∀ x, ‖m x‖ ≤ 1) ∧
      ∀ᵐ x ∂volume, ‖m x - u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ C * u.D₃ x

end RoundDrop.Splice
