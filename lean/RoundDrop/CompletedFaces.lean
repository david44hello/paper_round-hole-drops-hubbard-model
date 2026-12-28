-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Completed
public import RoundDrop.FacesResolution
public import RoundDrop.Rounding
public import RoundDrop.TiltCost
public import HubbardRegion.Large.Result

@[expose] public section
noncomputable section
namespace RoundDrop.Completed

open RoundDrop.Faces

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

open HubbardSurface.Sec1

/-- The only input to the cell floor here is the existing construction
of face trials. In particular it does not use Proposition 5.2. -/
lemma positive_of_faces (hf : FaceTrials d) : 0 < sigma d := by
  obtain ⟨c,C,hb⟩ := Size.energy_bounds d
  have hl : CoarseBound d := ⟨c,hb.pos,hb.low⟩
  exact tension_positive hl (recovery_of_faces (exchangeDensity_pos d).le (kappaConst_pos d)
    (surface_order d) (fun j => Size.whole_refill d j) hf)

theorem of_faces (hf : FaceTrials d) : CompletedBound d :=
  bound (positive_of_faces hf)

theorem of_resolution (hr : CompactResolution d) : CompletedBound d :=
  of_faces (faceTrials_of_resolution (surface_order d) hr)

/-- Sharp lower with all earlier estimates supplied, except the face
construction, joining, fixed-test localization and three BV inputs. -/
theorem lower_of_faces (hf : FaceTrials d) (hj : Joining d) (hl : Compact.FixedTest d)
    (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → Blowup.CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Blowup.Tangent p x) : Lower d := by
  obtain ⟨_,_,hb⟩ := Size.energy_bounds d
  exact lower hb (HubbardRegion.theorem_1_5 d) (positive_of_faces hf)
    (defects_of_tilt (tilted_bound d)) hj hl hβ hp htan

end RoundDrop.Completed
