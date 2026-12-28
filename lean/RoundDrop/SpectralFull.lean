-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpectralFullSpace
public import RoundDrop.SpectralFullEnergy

/-! Completeness of the variational spectrum in Lemma 7.1.
The expansion is on the form domain selected by F. Eigenspace dimensions
refer to L² classes, including all unoccupied modes at the top occupied level. -/

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Matrix
open Variational Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j} {a : ℕ → ℝ}

/-- The same countable family as in `Levels.eigenfamily` gives the whole
weak spectrum with multiplicities. The first j vectors are a rotation of F.
Every form-domain vector has an unconditional L² expansion and Parseval
identities for both its mass and its kinetic energy. -/
theorem Levels.complete_eigenfamily (ha : Levels F a) (hf : Minimizes (whole d) F)
    (hj : 1 ≤ j) :
    Tendsto a atTop atTop ∧
    ∃ (A : Matrix (Fin j) (Fin j) ℂ) (w : ℕ → Variational.Wave F), Aᴴ * A = 1 ∧
      pack (fun i : Fin j => w i.val) = corrected A F ∧
      Orthonormal ℂ (fun i => (w i).l2) ∧ (∀ n, Eigen (a n) (w n)) ∧
      (∀ m, let G := pack (fun i : Fin m => w i.val)
            Frame F G ∧ EigenTuple (whole d) G (fun i => a i.val) ∧
            kinetic (whole d) G = ∑ i ∈ Finset.range m, a i) ∧
      (∀ u : Variational.Wave F,
        HasSum (fun i => (w i).mass u • (w i).l2) u.l2 ∧
        HasSum (fun i => ‖(w i).mass u‖ ^ 2) (‖u.l2‖ ^ 2) ∧
        HasSum (fun i => a i * ‖(w i).mass u‖ ^ 2) (orbitalCost F u.grad)) ∧
      ∀ c : ℝ, ∃ s : Finset ℕ, (∀ i, i ∈ s ↔ a i = c) ∧
        eigenspace hf.1.1.1 c = Submodule.span ℂ (Set.range fun i : s => (w i.val).l2) ∧
        FiniteDimensional ℂ (eigenspace hf.1.1.1 c) ∧
        Module.finrank ℂ (eigenspace hf.1.1.1 c) = s.card := by
  obtain ⟨A,w,hA,hocc,he,hg⟩ := ha.eigenfamily hf hj
  have hw := OrderedFamily.of_frames he (fun m => (hg m).1)
  refine ⟨ha.tendsto_atTop hf hj,A,w,hA,hocc,hw.orthonormal,he,hg,fun u => ?_,fun c => ?_⟩
  · exact ⟨hw.expansion ha hf hj u,hw.parseval ha hf hj u,hw.energy_parseval ha hf hj u⟩
  · obtain ⟨s,hs⟩ := ha.finite_indices hf hj c
    exact ⟨s,hs,hw.eigenspace_eq ha hf hj hs,ha.finrank_eigenspace hf hj hs⟩

end RoundDrop
