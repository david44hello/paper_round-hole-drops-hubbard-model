-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowLimit

/-!
# Levels near the occupied edge

`RoundDrop.levelLimit_of_localRigidity` proves the first conclusion of
Lemma 7.1 from Lemma 2.3. The result uses the variational definition
`Levels` and applies to every minimizing tuple and every fixed signed shift.

* `WindowAverage` and `WindowLimit` give the nearly full balls with small
  defect and apply local rigidity to the pure minimizing state.
* `WindowLocal` derives slowly varying aligned envelopes from the two
  local trace tests. The key derivative estimate in `WindowLocalized`
  tests the gradient density with a cutoff of the projected gradient.
  `WindowSections` also gives the route via a single H¹ section of the
  minimizing line, as in the paper.
* `WindowEnvelopes` modulates the envelopes on both sides of the Fermi
  sphere. `WindowMoments` and `WindowSea` control the wrong-side mass.
* `WindowPackets` converts individual errors to uniform errors on the
  coefficient sphere. `WindowLower` tests the projected wave against
  the original packet by weak integration by parts. `WindowBlocks`
  compares added and removed traces using competitors constructed in
  `WindowTrials`. Monotonicity gives the individual level estimate.
-/
