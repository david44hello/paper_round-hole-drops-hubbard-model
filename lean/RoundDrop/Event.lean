-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Geometry

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {s : Sample} {j : ℕ} {ζ ξ : ℝ}

theorem ball_transfer {ρ σ : Operators d s} {δ : ℝ}
    (h : CloseProjected d s ρ σ δ) (j : ℕ) (ζ : ℝ) :
    |ballProbability d s j ζ ρ - ballProbability d s j ζ σ| ≤ δ := by
  classical
  let A : Occupation d s → Prop := fun S => Good d s j ζ (emptySites S)
  have hop := h (eventOp d s A) (by rw [projected_event]; exact event_contraction A)
  rw [projected_event] at hop
  have he : |stateExpect (eventOp d s A) ρ - stateExpect (eventOp d s A) σ| ≤ δ :=
    (Complex.abs_re_le_norm _).trans hop
  rw [event_expectation, event_expectation] at he
  exact he

theorem good_mono (hρ : 0 < rhoStarConst d) (hj : 1 ≤ j) (hz : ζ ≤ ξ)
    {X : Finset (Sites d s)} (h : Good d s j ζ X) : Good d s j ξ X := by
  obtain ⟨hx, y, hb, ht⟩ := h
  refine ⟨hx, y, ?_, ?_⟩
  · intro x hX
    have hR := mul_pos (mul_pos (stretch_pos d hj) (radius_pos hρ)) (s.R_pos d)
    exact Set.image_mono (Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_right (add_le_add_right hz 1) hR.le)) (hb x hX)
  · intro z t ht'
    exact (ht z t ht').trans (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg j))

theorem ballProbability_mono (hρ : 0 < rhoStarConst d) (hj : 1 ≤ j) (hz : ζ ≤ ξ)
    {ρ : Operators d s} (hp : ρ.IsPositive) :
    ballProbability d s j ζ ρ ≤ ballProbability d s j ξ ρ := by
  classical
  unfold ballProbability
  refine Finset.sum_le_sum fun S _ => ?_
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' ⟨h.1, good_mono hρ hj hz h.2⟩).elim
  · exact basisProb_nonneg hp S
  · exact le_rfl

def PositionsAt (d : Dim) (C : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n : ℕ in atTop,
    ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧ ProjectedDrop d C n ζ R₀ ε ∧ HubbardDrop d C n ζ R₀ ε

def ProjectedPositionsAt (d : Dim) (C : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n : ℕ in atTop,
    ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧ ProjectedDrop d C n ζ R₀ ε

theorem holes_of_positions (hsize : SizeResult d)
    (h : ∀ C, SizeConstant d C → PositionsAt d C) :
    HolesTheorem d := ⟨hsize, h⟩

end RoundDrop
