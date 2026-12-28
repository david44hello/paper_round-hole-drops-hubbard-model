-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsCAR
public import RoundDrop.SubsetCARMatrix

/-!
# Signed subsets in ordered coordinates

The state is built by successive signed slices, one coordinate at a
time. The two sign fields of `Normal` suffice. The joint law follows
from the same weighted inner-product identity as the normalization
and the reduced density matrix.
-/

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.CAR

open MeasureTheory HubbardRegion.Orbital HubbardDoping.Body RoundDrop.Number
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V] {j m : ℕ} {sg : V → V → ℝ}
  {f g : Finset V → ℂ}

omit [Fintype V] in
lemma test_sum (A X : Finset V) : (∑ x ∈ X, test A x) = count A X := by
  have h : X.filter (fun x => x ∈ A) = X ∩ A := by ext; simp
  unfold test count
  rw [← Finset.sum_filter,h]
  simp

/-- Every function of a sum of site values has the same expectation
in ordered coordinates and in the subset distribution. -/
lemma weighted_sq (h : Normal sg j f) (t : V → ℝ) (w : ℝ → ℝ) :
    (∑ z : Fin j → V, ‖state sg j f z‖^2 * w (∑ i, t (z i))) =
      ∑ X : Finset V, ‖f X‖^2 * w (∑ x ∈ X, t x) := by
  apply Complex.ofReal_injective
  have he := weighted_pair h.sign (show FixedSize j f from h.holes) f t (fun a => (w a : ℂ))
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  exact he

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

lemma finite_law (ψ : ManyBody V ℂ j) (D : Set (Fin j → V)) [DecidablePred (· ∈ D)] :
    ((finitePositionReadout V ℂ j).jointLaw ψ).real D =
      ∑ z, ‖ψ z‖^2 * (if z ∈ D then (1:ℝ) else 0) := by
  have hD : MeasurableSet D := MeasurableSet.of_discrete
  rw [Measure.real,PositionReadout.jointLaw,withDensity_apply _ hD]
  change (∫⁻ z in D, ENNReal.ofReal (‖ψ z‖^2) ∂(Measure.count : Measure (Fin j → V))).toReal = _
  rw [← lintegral_indicator hD,lintegral_count,tsum_fintype,ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ D <;> simp [hz]
  · intro z _
    by_cases hz : z ∈ D <;> simp [hz]

theorem counting_law (h : Normal sg j f) (A : Finset V) (E : Set ℝ) [DecidablePred (· ∈ E)] :
    ((finitePositionReadout V ℂ j).jointLaw (state sg j f)).real
        {z | (∑ i, test A (z i)) ∈ E} =
      ∑ X : Finset V, ‖f X‖^2 * (if count A X ∈ E then 1 else 0) := by
  rw [finite_law]
  simpa only [test_sum,Set.mem_ofPred_eq] using
    weighted_sq h (test A) (fun a => if a ∈ E then 1 else 0)

/-- The finite CAR realization for every sign rule admitted by Normal. -/
theorem realization : Realization := by
  intro X _ _ _ _ n hn s a ha
  cases n with
  | zero => omega
  | succ m =>
    exact ⟨state s (m+1) a,state_antisym ha.anti,state_unit ha,
      density_matrix ha _,counting_law ha⟩

end RoundDrop.Positions.CAR

namespace RoundDrop.Positions

open HubbardCoexistence Filter

theorem frame_deviation (d : Dim) : FrameDeviation d := CAR.deviation CAR.realization d

/-- The finite realization is discharged for the signed readout. -/
theorem from_large_case {d : Dim} {C : ℝ} (hc : SizeConstant d C) (hr : RoundTheorem d)
    (hlarge : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, LargeCase d C j ζ) :
    ProjectedPositionsAt d C :=
  from_signed hc hr CAR.realization hlarge

end RoundDrop.Positions
