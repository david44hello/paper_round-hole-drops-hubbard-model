-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.StateBase

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Orbitals
variable {d : Dim} {u : Orbitals d}

/-- Transfer a summable nonnegative weighted series through the spatial integral. -/
lemma weighted_integral {F : ℕ → Space d → ℝ} (h : u.IsState)
    (hp : ∀ i x, 0 ≤ F i x) (hi : ∀ i, Integrable (F i) volume)
    (hs : Summable fun i => u.ν i * (∫ x, F i x)) :
    Integrable (fun x => ∑' i, u.ν i * F i x) volume ∧
      (∫ x, ∑' i, u.ν i * F i x) = ∑' i, u.ν i * (∫ x, F i x) := by
  have hi' (i) : Integrable (fun x => u.ν i * F i x) volume := (hi i).const_mul _
  have ht := positive_series (fun i x => mul_nonneg (h.weights i).1 (hp i x)) hi'
    (by simp_rw [integral_const_mul]; exact hs)
  simp_rw [integral_const_mul] at ht
  exact ht

lemma IsState.normal_integral (h : u.IsState) :
    Integrable u.D₂ volume ∧ (∫ x, u.D₂ x) = ∑' i, u.ν i * (∫ x, u.normal i x) :=
  weighted_integral h (F := u.normal) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    h.normal_int h.normal_sum

lemma IsState.excess_price (h : u.IsState) : u.excess = u.price :=
  h.trial.price_integral.2

lemma IsState.normal_split (h : u.IsState) :
    (∑' i, u.ν i * u.orbitalCost i) + (1-alpha d) * (∫ x, u.D₂ x) =
      ∑' i, u.ν i * u.gradEnergy i := by
  rw [h.normal_integral.2,← tsum_mul_left,← h.trial.total.tsum_add (h.normal_sum.mul_left _)]
  exact tsum_congr fun i => by rw [← h.split_cost i]; ring

lemma IsState.translate_integrable (h : u.IsState) : Integrable u.D₃ volume :=
  spin_difference h.magnet_bound

end Orbitals

end RoundDrop
