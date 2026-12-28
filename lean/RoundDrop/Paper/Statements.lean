-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Comparison
public import RoundDrop.Perimeter

/-! Identification of the cell infimum and application of the three library proofs. -/

@[expose] public section
noncomputable section
namespace RoundResults

open HubbardCoexistence MeasureTheory Filter Topology
variable {d : Dim}

/-- The comparison file spells out the same cell problem on its own
copy of the data. This map keeps all four orbital fields. -/
def Layer.toCore (c : Layer d) : RoundDrop.Layer d :=
  ⟨⟨c.core.ν,c.core.G,c.core.grad,c.core.spin⟩,c.p,c.ψ⟩

def Layer.fromCore (c : RoundDrop.Layer d) : Layer d :=
  ⟨⟨c.core.ν,c.core.G,c.core.grad,c.core.spin⟩,c.p,c.ψ⟩

theorem Layer.cell_iff (c : Layer d) (s : ℝ) : c.IsCell s ↔ c.toCore.IsCell s := by
  constructor
  · rintro ⟨⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩,hj,hk,hl,hm,hn⟩,ho⟩
    exact ⟨⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩,hj,hk,hl,hm,hn⟩,ho⟩
  · rintro ⟨⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩,hj,hk,hl,hm,hn⟩,ho⟩
    exact ⟨⟨⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩,hj,hk,hl,hm,hn⟩,ho⟩

theorem Layer.price_eq (c : Layer d) (s : ℝ) : c.price s = c.toCore.price s := by
  cases d <;> rfl

theorem sigma_eq (d : Dim) : sigma d = RoundDrop.sigma d := by
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨c,s,hs,hc,h⟩
    exact ⟨c.toCore,s,hs,(c.cell_iff s).mp hc,(c.price_eq s).symm.trans h⟩
  · rintro ⟨c,s,hs,hc,h⟩
    let t := Layer.fromCore c
    exact ⟨t,s,hs,(t.cell_iff s).mpr hc,(t.price_eq s).trans h⟩

theorem perimeter_input (hg : DeGiorgi d) : RoundDrop.PerimeterFacts d :=
  RoundDrop.perimeter_facts (fun p hE hβ => hg _ hE _ hβ)

/-- Theorem 1.1 for d = 2 or 3, given sharp isoperimetry with rigidity,
and the De Giorgi
tangent and density conclusions. The three shape estimates use one center. -/
theorem theorem_1_1 (d : Dim) (iso : Isoperimetry d) (hg : DeGiorgi d) :
    RoundTheorem d := by
  have h := RoundDrop.theorem_1_1 d iso (perimeter_input hg)
  unfold RoundTheorem TwoTerms surfaceTerm
  rw [sigma_eq]
  cases d <;> exact h

/-- Theorem 1.2 for d = 2 or 3 under the same geometric hypotheses.
For each sufficiently large j the thresholds can depend on j.
Only the Hubbard model requires the extra volume restriction. -/
theorem theorem_1_2 (d : Dim) (iso : Isoperimetry d) (hg : DeGiorgi d) :
    HolesTheorem d := by
  have h := RoundDrop.theorem_1_2 d iso (perimeter_input hg)
  cases d <;> exact h

/-- Corollary 1.3 in dimensions two and three. The fixed increment
limit for each positive integer k needs no geometric input. The uniform
estimate for integer counts ζj ≤ k ≤ j with fixed 0 < ζ < 1 uses sharp
isoperimetry with rigidity and De Giorgi tangency with density. -/
theorem corollary_1_3 (d : Dim) :
    FixedIncrement d ∧ (Isoperimetry d → DeGiorgi d → UniformMerger d) := by
  constructor
  · cases d <;> exact RoundDrop.fixed_increment_unconditional _
  intro iso hg
  have h := (RoundDrop.corollary_1_3 d iso (perimeter_input hg)).2
  unfold UniformMerger surfaceTerm
  rw [sigma_eq]
  cases d <;> exact h

end RoundResults
