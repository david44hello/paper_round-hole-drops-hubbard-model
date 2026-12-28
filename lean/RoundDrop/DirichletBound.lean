-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FlatBulk
public import RoundDrop.FlatExpansion
public import RoundDrop.FlatTrial
public import RoundDrop.FlatLimit
public import RoundDrop.Proofs

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- The surface coefficient in the Dirichlet upper estimate. -/
def wallWeyl : Dim → ℝ
  | .d2 => 2 / (3 * Real.pi)
  | .d3 => 1 / (8 * Real.pi)

/-- The sharper upper bound of Remark 4.2. In addition to the geometric
inputs we use the two-term Dirichlet Riesz mean of order one on a ball.
The bound is obtained by comparison with scalar Dirichlet trial states. -/
theorem remark_4_2 (d : Dim) (iso : Isoperimetry d) (bv : PerimeterFacts d)
    (hf : OptimalBalls.FrankLarsonBall 1 d.toNat) :
    sigma d ≤ 1/4 * wallWeyl d * kappaConst d ^ ((d.toReal+1)/2) := by
  have hw : OptimalBalls.weylConst 1 (d.toNat-1) = wallWeyl d := by
    cases d
    · exact Flat.weyl2
    · exact Flat.weyl3
  have hp : 1+((d.toNat:ℝ)-1)/2 = (d.toReal+1)/2 := by
    cases d <;> norm_num [Dim.toNat,Dim.toReal]
  have ht := Flat.upper (theorem_1_1 d iso bv).2.1 (Flat.bulk d)
    (Flat.expansion d (Flat.bulk d) hf) (Flat.trial d)
  rwa [Flat.coeff,hw,hp] at ht

end RoundDrop
