-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Core
public import HubbardRegion.Gram.Bound

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Ortho
variable {d : Dim}

namespace Orbitals
variable (u : Orbitals d)

/-- Contributions before weighting by the occupation numbers. -/
def orbital (i : ℕ) (x : Space d) :=
  ∑ a, let v := u.grad i a x
       let w := u.P x v
       ‖w‖^2 + alpha d * ‖v-w‖^2

def orbitalCost (i : ℕ) := ∫ x, u.orbital i x

/-- Trial data in spectral coordinates. The common line is written using
a unit spinor at each point. No regularity of this choice is required. -/
structure Trial : Prop where
  state : u.IsState
  mass : Summable u.ν
  support : volume u.occupied ≠ ⊤
  line : ∀ᵐ x ∂volume, x ∈ u.occupied →
    ∃ w : Spinor, ‖w‖ = 1 ∧ ∀ v, u.P x v = ⟪w,v⟫_ℂ • w
  costInt : ∀ i, 0 < u.ν i → Integrable (u.orbital i) volume
  total : Summable (fun i => u.ν i * u.orbitalCost i)

def price :=
  (∑' i, u.ν i * u.orbitalCost i) + aCost d * volume.real u.occupied - kappaConst d * u.trace

def extract (S : Finset ℕ) : Tuple d S.card where
  value i := u.G ((S.equivFin.symm i).val)
  grad i := u.grad ((S.equivFin.symm i).val)

theorem orbital_nonneg (i : ℕ) (x : Space d) : 0 ≤ u.orbital i x :=
  Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg (alpha_pos d).le (sq_nonneg _))

theorem orbitalCost_nonneg (i : ℕ) : 0 ≤ u.orbitalCost i :=
  integral_nonneg (u.orbital_nonneg i)

variable {u} {S : Finset ℕ}

lemma Trial.lines (ht : u.Trial) (hS : ∀ i ∈ S, 0 < u.ν i) :
    ∀ᵐ x ∂volume, (∃ w, LineAt (u.extract S) x w) ∧
      (x ∈ phase (u.extract S) → x ∈ u.occupied ∧ project (u.extract S) x = u.P x) := by
  have hall : ∀ᵐ x ∂volume, ∀ i : Fin S.card,
      u.P x ((u.extract S).value i x) = (u.extract S).value i x :=
    ae_all_iff.mpr fun i => ht.state.aligned _ (hS _ (S.equivFin.symm i).property)
  filter_upwards [ht.line, hall] with x hl hx
  by_cases ho : x ∈ u.occupied
  · obtain ⟨w, hw, hp⟩ := hl ho
    have hline : LineAt (u.extract S) x w := by
      intro i
      exact ⟨_, (hx i).symm.trans (hp _)⟩
    exact ⟨⟨w,hline⟩, fun h => ⟨ho, funext fun v => (projected_unit h hw hline v).trans (hp v).symm⟩⟩
  · have hz : ∀ i, (u.extract S).value i x = 0 := by
      intro i
      rw [← hx i, P, ite_eq_right ho]
    refine ⟨⟨0, fun i => ⟨0, by simp [hz]⟩⟩, ?_⟩
    simp [phase, density, hz]

lemma Trial.subset (ht : u.Trial) (hS : ∀ i ∈ S, 0 < u.ν i) :
    phase (u.extract S) ≤ᵐ[volume] u.occupied := by
  filter_upwards [ht.lines hS] with x hx
  exact fun h => (hx.2 h).1

lemma Trial.competitor (ht : u.Trial) (hS : ∀ i ∈ S, 0 < u.ν i) :
    Competitor (whole d) (u.extract S) := by
  refine competitor_iff.mpr ⟨⟨fun i => ht.state.h1 _, ?_, ?_⟩,
    ne_top_of_le_ne_top ht.support (measure_mono_ae (ht.subset hS))⟩
  · ext i k
    rw [gram, Matrix.of_apply, Matrix.one_apply]
    have hm := ht.state.gram _ _ (hS _ (S.equivFin.symm i).property)
      (hS _ (S.equivFin.symm k).property)
    simpa [extract, whole, Subtype.val_inj] using hm
  · filter_upwards [ht.lines hS] with x hx
    exact hx.1

lemma Trial.partial_kinetic (ht : u.Trial) (hS : ∀ i ∈ S, 0 < u.ν i) :
    kinetic (whole d) (u.extract S) ≤ ∑ i ∈ S, u.orbitalCost i := by
  let g (i : Fin S.card) := u.orbital (S.equivFin.symm i).val
  have hi (i : Fin S.card) : Integrable (g i) volume :=
    ht.costInt _ (hS _ (S.equivFin.symm i).property)
  have hsum : Integrable (fun x => ∑ i, g i x) volume := integrable_finsetSum _ fun i _ => hi i
  have hs : NullMeasurableSet (phase (u.extract S)) volume :=
    phase_nullMeasurable (ht.competitor hS).1.1
  calc
    _ = ∫ x in phase (u.extract S), ∑ i, g i x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (ht.lines hS), ae_restrict_mem₀ hs] with x hx hx'
      simp only [kineticDensity, (hx.2 hx').2]
      rfl
    _ ≤ ∫ x, ∑ i, g i x := setIntegral_le_integral hsum
      (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => u.orbital_nonneg _ x)
    _ = _ := by
      rw [integral_finsetSum _ fun i _ => hi i]
      exact (Equiv.sum_comp S.equivFin.symm (fun i : S => u.orbitalCost i.val)).trans
        (Finset.sum_coe_sort S u.orbitalCost)

theorem Trial.subfamily (ht : u.Trial) (ha : 0 ≤ aCost d) (hS : ∀ i ∈ S, 0 < u.ν i) :
    energyAt d S.card ≤ (∑ i ∈ S, u.orbitalCost i) + aCost d * volume.real u.occupied :=
  (cost_le (ht.competitor hS)).trans
    (add_le_add (ht.partial_kinetic hS)
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ht.support (measure_mono_ae (ht.subset hS))) ha))

end Orbitals

end RoundDrop
