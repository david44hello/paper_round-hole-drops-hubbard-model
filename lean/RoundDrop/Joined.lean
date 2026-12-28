-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Pay
public import RoundDrop.Turn
public import RoundDrop.AlignedMask
public import RoundDrop.ScalarLayer
public import RoundDrop.SpliceConclusion
public import RoundDrop.DirectionResult

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- The joining lemma, including the common spin direction, vacuum and
half-space cases. The compact part is realized as a positive contraction. -/
theorem joining (d : Dim) : Joining d :=
  Splice.joining_of_pieces (direction_smooth d) (funding d)
    (Splice.mask d) (turn d) (Splice.amplitudes d)

end RoundDrop
