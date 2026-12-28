-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Deductions
public import RoundDrop.Reduction
public import RoundDrop.VariationalFamily
public import RoundDrop.Identity
public import RoundDrop.CompactPhase

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

/-- All the earlier estimates used in the deductions, with their
witnesses provided by the connected-region theorems. -/
theorem earlier (d : Dim) : Earlier d :=
  ⟨attainment d, connected d, HubbardRegion.lemmas_3_2_3_4_3_5 d,
    HubbardRegion.theorem_1_5 d, continuum_lower d, continuum_order d,
    fun j => Size.whole_refill d j, scale_inequality d, volume_share d⟩

/-- The local density identity and uniform bounds of Lemma 2.2. -/
theorem lemma_2_2 (d : Dim) : Targets.lemma_2_2 d := by
  obtain ⟨_,_,hb⟩ := Size.energy_bounds d
  exact density_of_bounds hb

theorem lemma_7_3_of_excess (h : ExcessBound d) : Targets.lemma_7_3 d := by
  obtain ⟨_,_,hb⟩ := Size.energy_bounds d
  exact uniform_from_defects hb h

theorem continuum_of_tilt (hi : Isoperimetry d) (ht : TiltedBound d) (hf : FaceTrials d)
    (hl : Lower d) (he : LevelLimit d) :
    RoundTheorem d ∧ Binding d :=
  continuum_chain (earlier d) hi hf hl (lemma_7_3_of_excess (defects_of_tilt ht)) (spectral_existence d) he

theorem surface_of_faces (hf : FaceTrials d) : Targets.lemma_4_1 d ∧ Targets.proposition_6_1 d :=
  surface_from_trials (earlier d) hf

theorem level_results (he : LevelLimit d) : Targets.lemma_7_1 d :=
  ⟨spectral_existence d, he, multiplicity_of_levels he⟩

theorem binding_of_energy (h : TwoTerms d) (he : LevelLimit d) : Binding d :=
  binding_of_limits (HubbardSurface.Sec1.exchangeDensity_pos d).le (alpha_pos d).le (attainment d)
    (spectral_existence d) he h

end RoundDrop
