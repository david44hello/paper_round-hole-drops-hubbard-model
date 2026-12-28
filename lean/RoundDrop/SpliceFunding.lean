-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceProfiles

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

/-- A common nonnegative majorant for the pointwise error terms.
The constant B may depend on the physical width. -/
structure Pays (Q : Window d) (e : Exterior) (u : Orbitals d) (w B : ℝ)
    (m : Space d → Direction) (p : Direction) (J : Space d → ℝ) : Prop where
  integrable : IntegrableOn J (Q.inside w) volume
  nonneg : ∀ᵐ x ∂volume, x ∈ Q.inside w → 0 ≤ J x
  base : ∀ᵐ x ∂volume, x ∈ Q.inside w → basic Q e u w x ≤ J x
  kinetic : ∀ᵐ x ∂volume, x ∈ turnZone Q w → u.kineticAt x / w^2 ≤ J x
  defects : ∀ᵐ x ∂volume, x ∈ buffer Q w → B * (u.D₂ x + u.D₃ x) ≤ J x
  cap : ∀ᵐ x ∂volume, x ∈ shell Q w → ‖m x + p‖ ≤ 4/w → 1 ≤ J x

def Funding (d : Dim) : Prop :=
  ∀ B : ℝ → ℝ, (∀ w, 1 ≤ w → 0 < B w) →
    WindowEstimate d fun _ Q e u w err =>
      32*w^2 ≤ Q.s ∧ ∀ m : Space d → Direction, Measurable m →
        ∃ p : Direction, ‖p‖ = 1 ∧ ∃ J : Space d → ℝ,
          Pays Q e u w (B w) m p J ∧ (∫ x in Q.inside w, J x) ≤ err

end RoundDrop.Splice
