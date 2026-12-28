-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Slow
public import RoundDrop.Join
public import RoundDrop.Lower
public import RoundDrop.Spectrum
public import RoundDrop.Fluctuation

@[expose] public section
noncomputable section
namespace RoundDrop.Targets

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! Statements of the supporting results. These definitions are propositions.
No proofs are inferred from their presence here. -/

def lemma_2_1 (d : Dim) : Prop := ExcessBound d
def lemma_2_2 (d : Dim) : Prop := DensityIdentity d
def lemma_2_3 (d : Dim) : Prop := LocalRigidity d
def lemma_3_1 (d : Dim) : Prop := Texture.SlowSea d
def lemma_3_2 (d : Dim) : Prop := Joining d
def lemma_4_1 (d : Dim) : Prop := Tension d
def proposition_4_3 (d : Dim) : Prop := CubeBound d
def lemma_5_1 (d : Dim) : Prop := Localization d
def proposition_5_2 (d : Dim) : Prop := Lower d
def proposition_6_1 (d : Dim) : Prop := Upper d
def lemma_7_1 (d : Dim) : Prop := SpectralExistence d ∧ LevelLimit d ∧ Multiplicity d
def lemma_7_2 : Prop :=
  ∀ (X H : Type) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Fermions.Fluctuation μ H
def lemma_7_3 (d : Dim) : Prop := UniformDensity d

end RoundDrop.Targets
