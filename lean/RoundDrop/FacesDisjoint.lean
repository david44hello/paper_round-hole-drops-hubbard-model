-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesArray

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set
open scoped Classical

variable {d : Dim} {s : ℝ} {u : Orbitals d}

def Motion (d : Dim) : Prop :=
  ∀ a : Orbitals d, a.IsState → ∀ t : Tile d,
    ∃ u : Orbitals d, u.IsState ∧
      (∀ x, u.rho x = a.rho (t.coord x) ∧ u.kineticAt x = a.kineticAt (t.coord x) ∧
        u.spin x = a.spin (t.coord x)) ∧
      ∀ f : Space d → Spinor, u.gammaForm f = a.gammaForm (f ∘ t.place)

lemma form_box (hu : u.IsState)
    (hoff : ∀ᵐ x ∂volume, x ∉ OptimalBalls.cube d.toNat s → x ∉ u.occupied)
    (t : Tile d) (f : Space d → Spinor) :
    u.gammaForm (f ∘ t.place) = u.gammaForm (test t s f) := by
  refine tsum_congr fun i => ?_
  rcases (hu.weights i).1.eq_or_lt with hz|hp
  · simp [← hz]
  congr 3
  apply integral_congr_ae
  filter_upwards [vanishing hu i hp,hoff] with x hx ho
  by_cases h : x ∈ OptimalBalls.cube d.toNat s
  · simp [test,h]
  simp [(hx (ho h)).1]

theorem direct_of_motion (hm : Motion d) : DirectSums d := by
  intro a s ha hoff ι _ q hd
  cases isEmpty_or_nonempty ι with
  | inl h =>
    refine ⟨vacuum d,vacuum_state d,fun i => isEmptyElim i,?_,?_⟩
    · simp
    · simp
  | inr h =>
    obtain ⟨e⟩ : Nonempty (ℕ ≃ ι × ℕ) := nonempty_equiv_of_countable
    choose v hv hr hf using fun i => hm a ha (q i)
    let A (i) := (q i).box s
    have hs : Separated v A := by
      refine ⟨hv,hd,fun i => ?_⟩
      filter_upwards [(q i).preserves.quasiMeasurePreserving.ae hoff] with x hx hxi
      simp only [Orbitals.occupied,mem_ofPred_eq,(hr i x).1]
      exact hx hxi
    refine ⟨stack v e,hs.state_stack e,fun i => ?_,?_,?_⟩
    · filter_upwards [hs.almost_clean] with x hx hi
      obtain ⟨hρ,_,hspin,he⟩ := hs.inside e hx hi
      exact ⟨hρ.trans (hr i x).1,he.trans (hr i x).2.1,
        fun hocc => (hspin hocc).trans (hr i x).2.2⟩
    · filter_upwards [hs.almost_clean] with x hx ho
      exact hs.outside e hx (fun i hi => ho (mem_iUnion.mpr ⟨i,hi⟩))
    · intro f hmem
      rw [hs.form e hmem]
      exact Finset.sum_congr rfl fun i _ => (hf i f).trans (form_box ha hoff _ _)

end Faces
end RoundDrop
