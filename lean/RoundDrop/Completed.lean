-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.CompletedCost
public import RoundDrop.Mollified
public import RoundDrop.BlowupFinish

@[expose] public section
noncomputable section
namespace RoundDrop.Completed

open RoundDrop.Faces

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-- The completed-window comparison follows from positive surface
tension. The two bulk cases are tested by repeating defects on the
corresponding side of the wall in one larger admissible cell. -/
theorem bound (hσ : 0 < sigma d) : CompletedBound d := by
  intro Q e w c hs hw hc
  have hR : 1 ≤ Q.s+4*w := by linarith
  cases e with
  | half => exact half hσ hs hw hc
  | full =>
    rw [energy_pull]
    exact bulk (b := 1) hσ hR (Or.inr rfl) (enclose hs hw hc)
  | empty =>
    rw [energy_pull]
    exact bulk (b := 0) hσ hR (Or.inl rfl) (enclose hs hw hc)

/-- In particular, no gluing or resolution assumption is needed beyond
the one already used for the positive cell floor. -/
theorem cube (hσ : 0 < sigma d) (hj : Joining d) : CubeBound d :=
  cube_of_joining hj (bound hσ)

/-- Proposition 5.2 after discharging the mollification and completed
window inputs. The three geometric inputs are left explicit. -/
theorem lower {c C : ℝ} (hb : Size.Bounds d c C) (hsize : SizeResult d)
    (hσ : 0 < sigma d) (hx : ExcessBound d) (hj : Joining d) (hl : Compact.FixedTest d)
    (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → Blowup.CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Blowup.Tangent p x) : Lower d :=
  Blowup.lower hb hsize hσ.le hx hj (bound hσ) hl hβ (Mollified.extension d) hp htan

end RoundDrop.Completed
