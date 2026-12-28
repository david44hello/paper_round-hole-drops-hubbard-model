-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Chain
public import RoundDrop.FourierH1
public import RoundDrop.SlowProof

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {c C : ℝ}

/-- Lemma 3.1, using the actual L² quadratic forms of a spinless
Fermi sea in each patch and the physical-momentum kinetic integral. -/
theorem lemma_3_1 (d : Dim) : Targets.lemma_3_1 d := Texture.slow_sea d

/-- Lemma 7.3 reduced to Lemma 2.1 and the earlier surface-order bounds. -/
theorem uniform_from_defects (hb : Size.Bounds d c C) (h : ExcessBound d) : UniformDensity d :=
  uniform_from_excess hb (finite_momentum d) h

theorem continuum_from_defects (p : Earlier d) (hb : Size.Bounds d c C) (hi : Isoperimetry d)
    (hx : ExcessBound d) (htrial : FaceTrials d) (hl : Lower d)
    (hs : SpectralExistence d) (he : LevelLimit d) : RoundTheorem d ∧ Binding d :=
  continuum_chain p hi htrial hl (uniform_from_defects hb hx) hs he

end RoundDrop
