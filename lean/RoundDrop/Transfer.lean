-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Event
public import HubbardRegion.TransferSize

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Adapt the threshold argument of HubbardRegion.TransferSize to
the event that tests all balls at once. The side constant A is unchanged. -/
theorem transfer_one {d : Dim} {j : ℕ} {A ζ : ℝ}
    (hρ₀ : 0 < rhoStarConst d) (hj₀ : 1 ≤ j) (hz : 0 < ζ)
    (ht : Transfer d j)
    (hproj : ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ProjectedDrop d A j (ζ/2) B ε) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ProjectedDrop d A j ζ B δ ∧ HubbardDrop d A j ζ B δ := by
  obtain ⟨U₀, C, _, hC, ht'⟩ := ht
  obtain ⟨B, ε, hB, he, hp'⟩ := hproj
  let δ := min ε (min 1 (ε / (2*C)))
  let B' := max B (max 1 (max U₀ (max (2*C/ε) (2*C/ζ))))
  have hδ : 0 < δ := by unfold δ; positivity
  have hBB : B ≤ B' := le_max_left _ _
  refine ⟨B', δ, hB.trans_le hBB, hδ, ?_, ?_⟩
  · intro s hr hl hj ρ hρ
    have hη : δ / (s.R d)^2 ≤ ε / (s.R d)^2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h' : IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ :=
      ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.trans (by gcongr)⟩
    have hgood := hp' s (hBB.trans hr) hl hj ρ h'
    exact (le_trans (by linarith : 1-ζ ≤ 1-ζ/2) hgood).trans
      (ballProbability_mono hρ₀ hj₀ (half_le_self hz.le) hρ.1)
  · intro s hr hl hn ρ hρ
    have hs : 1 ≤ s.R d := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
    have hu := sample_U_large hs
    have hrest := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
    have hU₀ : U₀ ≤ s.U :=
      ((le_max_left _ _).trans hrest).trans
        ((le_self_pow₀ hs (by decide : (3:ℕ) ≠ 0)).trans hu)
    have hcut := (le_max_right _ _).trans hrest
    have hd : δ ≤ min 1 (ε / (2*C)) := min_le_right _ _
    obtain ⟨hN, hη, hprob⟩ := transfer_bounds hC s.positive hs hu
      (Nat.cast_nonneg (torusSites d s.L)) he hz (hd.trans (min_le_left _ _))
      (hd.trans (min_le_right _ _)) ((le_max_left _ _).trans hcut)
      ((le_max_right _ _).trans hcut) hn
    obtain ⟨σ, hσ, hclose⟩ := ht' s hU₀ hN ρ hρ
    have h' : IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) σ :=
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.trans (by gcongr)⟩
    have hgood := hp' s (hBB.trans hr) hl hρ.1 σ h'
    have hdiff := abs_le.mp ((ball_transfer hclose j (ζ/2)).trans hprob)
    exact (le_trans (by linarith only [hgood, hdiff.1] :
      1-ζ ≤ ballProbability d s j (ζ/2) ρ) (ballProbability_mono hρ₀ hj₀
        (half_le_self hz.le) hρ.2.1))


theorem transfer_all {d : Dim} {C : ℝ} (hρ : 0 < rhoStarConst d)
    (ht : ∀ j : ℕ, 1 ≤ j → Transfer d j) (hp : ProjectedPositionsAt d C) : PositionsAt d C := by
  intro ζ hz
  filter_upwards [eventually_ge_atTop 1, hp (ζ/2) (half_pos hz)] with j hj h
  exact transfer_one hρ hj hz (ht j hj) h

end RoundDrop
