-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupBump
public import RoundDrop.Extraction

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-- Proposition 5.2 conditional on the earlier estimates and four
specific geometric inputs. Extension is the smooth extension at width
zero for a single specified cutoff and mollifier. The other three
inputs are existence of the perimeter measure, local BV Poincaré and
the tangent theorem with its cubical density normalization. -/
theorem lower {c C : ℝ} (hb : Size.Bounds d c C) (hsize : SizeResult d)
    (hσ : 0 ≤ sigma d) (hx : ExcessBound d) (hj : Joining d) (hcb : CompletedBound d)
    (hl : Compact.FixedTest d)
    (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β)
    (hm : Extension d)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Tangent p x) : Lower d :=
  lower_of_mollification hb hsize hσ hx hj hcb (Compact.extraction hb hx hl hβ)
    (mollification_of_extension hm) hp htan

end RoundDrop.Blowup
