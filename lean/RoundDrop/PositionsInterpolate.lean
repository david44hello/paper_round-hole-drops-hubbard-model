-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsPattern

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.Expanding

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Discrete HubbardRegion.Large HubbardRegion.Orbital
open HubbardSurface.Sec1 HubbardSurface.Sec5
variable {W R M E ε C ζ η : ℝ} {t : Sample}

namespace Interpolate
variable {n : ℕ} {L : ℝ}

def record (x : Fin k → Cube n L) : PointConfig n L :=
  ⟨k,Quotient.mk _ x⟩

lemma finite_fiber (k : ℕ) (p : PointConfig n L) :
    Set.Finite {x : Fin k → Cube n L | record x = p} := by
  classical
  let A := {x : Fin k → Cube n L | record x = p}
  rcases A.eq_empty_or_nonempty with he|⟨x,hx⟩
  · change A.Finite
    rw [he]
    exact Set.finite_empty
  refine (Set.finite_range (fun σ : Equiv.Perm (Fin k) => x ∘ σ)).subset ?_
  intro y hy
  have h : record x = record y := Eq.trans hx (Eq.symm hy)
  have hq : Quotient.mk (symSetoid (Cube n L) k) x = Quotient.mk _ y :=
    eq_of_heq (Sigma.mk.inj h).2
  exact Quotient.exact hq

lemma closed_words (k : ℕ) {S : Set (PointConfig n L)} (hs : S.Finite) :
    IsClosed {x : Fin k → Cube n L | record x ∈ S} := by
  let : T1Space (Fin k → Cube n L) := by
    change T1Space (Fin k → {y : Fin n → ℝ // ∀ i, |y i| ≤ L/2})
    infer_instance
  apply Set.Finite.isClosed
  refine (hs.biUnion (fun p _ => finite_fiber k p)).subset ?_
  intro x hx
  exact Set.mem_iUnion.mpr ⟨record x,Set.mem_iUnion.mpr ⟨hx,rfl⟩⟩

def sym (f : (Fin k → Cube n L) → ℝ) :
    Quotient (symSetoid (Cube n L) k) → ℝ :=
  Quotient.lift (fun x => ∏ σ : Equiv.Perm (Fin k), f (x ∘ σ)) (by
    rintro x y ⟨σ,rfl⟩
    exact (Equiv.prod_comp (Equiv.mulLeft σ) (fun τ => f (x ∘ τ))).symm)

lemma continuous_sym {f : (Fin k → Cube n L) → ℝ} (hf : Continuous f) :
    Continuous (sym f) := by
  apply continuous_coinduced_dom.mpr
  change Continuous fun x => ∏ σ : Equiv.Perm (Fin k), f (x ∘ σ)
  exact continuous_finsetProd _ fun σ _ => hf.comp
    (continuous_pi fun i => continuous_apply (σ i))

lemma word_test (k : ℕ) {S : Set (PointConfig n L)} (hs : S.Finite)
    (P : PointConfig n L → Prop) [DecidablePred P] :
    ∃ f : Quotient (symSetoid (Cube n L) k) → ℝ,
      Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ x, (⟨k,x⟩ : PointConfig n L) ∈ S → f x = if P ⟨k,x⟩ then 1 else 0 := by
  classical
  let : NormalSpace (Fin k → Cube n L) := by
    change NormalSpace (Fin k → {y : Fin n → ℝ // ∀ i, |y i| ≤ L/2})
    infer_instance
  obtain ⟨f,h0,h1,hf⟩ := exists_continuous_zero_one_of_isClosed
    (closed_words k (hs.inter_of_left {p | ¬P p}))
    (closed_words k (hs.inter_of_left {p | P p}))
    (Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.2))
  refine ⟨sym f,continuous_sym f.continuous,?_,?_⟩
  · intro q
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact ⟨Finset.prod_nonneg fun _ _ => (hf _).1,
      Finset.prod_le_one₀ (fun _ _ => (hf _).1) (fun _ _ => (hf _).2)⟩
  intro q hq
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  change record x ∈ S at hq
  change (∏ σ : Equiv.Perm (Fin k), f (x ∘ σ)) = if P (record x) then 1 else 0
  split
  · rename_i hp
    refine Finset.prod_eq_one fun σ _ => h1 ?_
    have he : record x = record (x ∘ σ) := congrArg (Sigma.mk k)
      (Quotient.sound (s := symSetoid (Cube n L) k) ⟨σ,rfl⟩)
    exact ⟨he ▸ hq,show P (record (x ∘ σ)) from he ▸ hp⟩
  rename_i hp
  exact Finset.prod_eq_zero (Finset.mem_univ (Equiv.refl (Fin k))) (h0 ⟨hq,hp⟩)

/-- The localization comparison in F is stated for continuous tests.
For a fixed set of lattice placements only finitely many records are
observed, so any event on them has an exact continuous representative. -/
theorem continuous_event {S : Set (PointConfig n L)} (hs : S.Finite)
    (P : PointConfig n L → Prop) [DecidablePred P] :
    ∃ f : PointConfig n L → ℝ, Continuous f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ x ∈ S, f x = if P x then 1 else 0 := by
  choose g hg hr he using fun k => word_test k hs P
  exact ⟨fun x => g x.1 x.2,continuous_sigma_iff.mpr hg,fun x => hr _ _,fun x hx => he _ _ hx⟩

end Interpolate
end RoundDrop.Positions.Expanding
