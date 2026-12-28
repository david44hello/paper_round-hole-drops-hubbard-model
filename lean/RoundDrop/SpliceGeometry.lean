-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Join

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

def shell (Q : Window d) (w : ℝ) := {x | -w ≤ Q.depth x ∧ Q.depth x ≤ 3*w}

def turnZone (Q : Window d) (w : ℝ) := {x | w ≤ Q.depth x ∧ Q.depth x ≤ 3*w}

def rim (Q : Window d) := {x | -1 ≤ Q.depth x ∧ Q.depth x ≤ 0}

def wallZone (Q : Window d) (w : ℝ) :=
  {x ∈ Q.inside w | Q.depth x ≤ 0 ∧ -1 ≤ Q.height x ∧ Q.height x ≤ 0}

def buffer (Q : Window d) (w : ℝ) := {x | -1 ≤ Q.depth x ∧ Q.depth x ≤ 3*w}

/-- Geometric terms in the construction with a smoothed magnetization.
K may be fixed after all spin and cutoff estimates, before choosing the
coefficient and radius of the local defect term. -/
structure Charges (Q : Window d) (e : Exterior) (u : Orbitals d) (w K err : ℝ) : Prop where
  area : volume.real (shell Q w) / w^2 ≤ err
  kinetic : (∫ x in turnZone Q w, u.kineticAt x) / w^2 ≤ err
  mismatch : volume.real (rim Q ∩ symmDiff u.occupied (Q.target e)) ≤ err
  wall : e = .half → volume.real (wallZone Q w) ≤ err
  defects : K * (∫ x in buffer Q w, u.D₂ x + u.D₃ x) ≤ err

def Geometry (d : Dim) : Prop :=
  ∀ K : ℝ → ℝ, (∀ w, 1 ≤ w → 0 < K w) →
    WindowEstimate d fun _ Q e u w err => Charges Q e u w (K w) err

end RoundDrop.Splice
