-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostProof

/-!
# Tilted cost in Lemma 2.1

Apply the earlier lattice pair bound and the translation estimate to a
single dyadic block. First fix the physical length of the block and then
refine the mesh. At this fixed length, L² approximation of the spinors
suffices for the difference quotients. Rounding to a nearest point in
the closed set of aligned fibres preserves the spin constraint, and a
common scalar restores the Bessel bound.

As the physical lengths decrease to zero, the difference quotients
converge strongly to the weak derivatives. The exterior weight in the
planar turning form has no effect on the limit since the derivatives
vanish off the occupied set. Throughout the finite-subfamily argument
the original magnetization is retained, even on cells where all selected
orbitals vanish. Finally pass to fractional occupations and integrate
over translations.
-/

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion MeasureTheory

/-- The tilted excess bounds the change under each translation in the
unit cube with one constant for the entire cube. -/
theorem tilted_shift_bound (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Orbitals d, u.IsState → ∀ z : Space d, (∀ i, |z i| ≤ 1) →
      (alpha d - (1-thetaVal d)) * (∫ x, u.D₂ x) +
        c * (∫ x, ‖u.magnet (x+z) - u.magnet x‖^2) ≤ u.excess := by
  obtain ⟨c,hc,h⟩ := TiltCost.shift_bound_all (TiltCost.finite_of_grid (TiltCost.grid_density d))
  exact ⟨c,hc,fun u hu z hz => add_le_of_le_sub_left (h u hu z hz)⟩

/-- Lemma 2.1 at the smaller kinetic coefficient for all states. -/
theorem tilted_bound (d : Dim) : TiltedBound d :=
  TiltCost.tilted_of_finite (TiltCost.finite_of_grid (TiltCost.grid_density d))

end RoundDrop
