-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Foundations
public import RoundDrop.TiltCost
public import RoundDrop.Triple

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- The excess controls all three defect integrals for a general state. -/
theorem lemma_2_1 (d : Dim) : Targets.lemma_2_1 d := defects_of_tilt (tilted_bound d)

/-- Uniform density of a minimizer in its occupied region. -/
theorem lemma_7_3 (d : Dim) : Targets.lemma_7_3 d :=
  lemma_7_3_of_excess (lemma_2_1 d)

variable {d : Dim}

theorem round_of_surfaces (hi : Isoperimetry d) (hf : FaceTrials d) (hl : Lower d) :
    RoundTheorem d :=
  round_from_estimates hi (recovery_from_tiling hf) hl (lemma_7_3 d)

theorem continuum_of_surfaces (hi : Isoperimetry d) (hf : FaceTrials d) (hl : Lower d)
    (he : LevelLimit d) : RoundTheorem d ∧ Binding d :=
  continuum_of_tilt hi (tilted_bound d) hf hl he

theorem scaled_compactness {N : ℕ → ℕ} {G : ∀ n, Tuple d (N n)} {b : ℕ → Space d}
    {R : ℝ} (ht : Tendsto N atTop atTop) (hj : ∀ i, 1 ≤ N i)
    (hf : ∀ i, Minimizes (whole d) (G i))
    (hR : ∀ i, ∀ᵐ x ∂volume, x ∈ phase (G i) → ‖(stretch d (N i))⁻¹ • (x-b i)‖ ≤ R) :
    ∃ (k : ℕ → ℕ) (E : Set (Space d)), StrictMono k ∧ Profile d E ∧
      Tendsto (fun i => volume (symmDiff (scaledPhase (G (k i)) (b (k i))) E)) atTop (𝓝 0) := by
  obtain ⟨_,_,hb⟩ := Size.energy_bounds d
  exact Compact.phase_compactness hb (lemma_2_1 d) ht hj hf hR

end RoundDrop
