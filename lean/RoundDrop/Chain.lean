-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Targets
public import RoundDrop.Examples
public import RoundDrop.Shape
public import RoundDrop.Rounding
public import RoundDrop.Transfer
public import RoundDrop.Multiplicity
public import HubbardRegion.Transfer.Lemma

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
variable {d : Dim}

/-- Consequences needed from the earlier papers, separated from the
estimates proved in the round-drop argument. -/
structure Earlier (d : Dim) : Prop where
  attained : ∀ j : ℕ, 1 ≤ j → Attained (whole d) j
  connected : ∀ j : ℕ, 1 ≤ j → ConnectedMinimizers (whole d) j
  geometry : GeometricEstimates d
  size : SizeResult d
  lower : CoarseBound d
  bounds : SurfaceOrder d
  refill : Refill d
  dilations : ScaleInequality d
  virial : VolumeShare d

theorem Earlier.recovery (p : Earlier d) (h : FaceTrials d) : Recovery d :=
  recovery_of_faces (exchangeDensity_pos d).le (kappaConst_pos d) p.bounds p.refill h

/-- One fixed-cell estimate controls both the cell floor and the
continuum upper bound. -/
theorem surface_from_trials (p : Earlier d) (h : FaceTrials d) :
    Tension d ∧ Upper d :=
  ⟨tension_from_bounds p.lower (p.recovery h), upper_of_recovery (p.recovery h)⟩

theorem level_count (p : Earlier d) (he : LevelLimit d) : Multiplicity d :=
  plateau_negligible (kappaConst_pos d) (exchangeDensity_pos d).le (alpha_pos d).le
    p.virial p.dilations p.bounds he

/-- Reduction of the two continuum conclusions. The estimate for
the initial levels is needed only for fixed increments. -/
theorem continuum_chain (p : Earlier d) (hi : Isoperimetry d)
    (htrial : FaceTrials d) (hl : Lower d) (hu : UniformDensity d)
    (hs : SpectralExistence d) (he : LevelLimit d) : RoundTheorem d ∧ Binding d := by
  obtain ⟨ht, hupper⟩ := surface_from_trials p htrial
  have hr := round_of_profiles (rhoStarConst_pos d) p.attained p.connected p.geometry hi
    ht.1 (lower_profile hl) hupper hu
  exact ⟨hr, binding_of_limits (exchangeDensity_pos d).le (alpha_pos d).le
    p.attained hs he hr.2.1⟩

/-- The Hubbard conclusion follows for any unchanged admissible side
constant from the projected estimate at half the tolerance. -/
theorem positions_chain (hs : SizeResult d)
    (hp : ∀ C, SizeConstant d C → ProjectedPositionsAt d C) : HolesTheorem d :=
  holes_of_positions hs fun C hc =>
    transfer_all (rhoStarConst_pos d) (fun j _ => HubbardRegion.lemma_6_2 d j) (hp C hc)

end RoundDrop
