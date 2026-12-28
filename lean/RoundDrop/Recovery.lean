-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Profile
public import RoundDrop.Witness

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

/-- Energy of the explicit linear wall per unit area. -/
def wallCost (d : Dim) := rhoStarConst d + 2/3 * aCost d

/-- Lemma 4.1. -/
def Tension (d : Dim) : Prop := 0 < sigma d ∧ sigma d ≤ wallCost d

/-- Recovery at a fixed competitor in the defining cell problem, before
the infimum over competitors. -/
def Recovery (d : Dim) : Prop :=
  ∀ r ∈ cellPrices d, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    normalized d n ≤ r * area d + ε

/-- Only the earlier, non-sharp surface order lower estimate is needed here. -/
def CoarseBound (d : Dim) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 1 ≤ j →
    kappaConst d * j + c * surfaceScale d j ≤ energyAt d j

theorem area_nonneg (d : Dim) : 0 ≤ area d := ENNReal.toReal_nonneg

lemma recovery_bound (h : Recovery d) {c : ℝ}
    (hc : ∀ j : ℕ, 1 ≤ j → kappaConst d * j + c * surfaceScale d j ≤ energyAt d j)
    (r : ℝ) (hr : r ∈ cellPrices d) : c ≤ r * area d := by
  by_contra! hb
  have hp := half_pos (sub_pos.mpr hb)
  obtain ⟨j,hj,hu⟩ := ((eventually_ge_atTop 1).and (h r hr _ hp)).exists
  have hl : c ≤ normalized d j := by
    rw [normalized, le_div_iff₀ (scale_pos d hj)]
    linarith only [hc j hj]
  linarith only [hb, hl, hu]

/-- The earlier lower bound is uniform in the cell. Thus one can obtain
strict positivity even before identifying the sharp lower bound. -/
theorem cell_floor (hl : CoarseBound d) (hu : Recovery d) :
    ∃ b : ℝ, 0 < b ∧ b ∈ lowerBounds (cellPrices d) := by
  obtain ⟨c, hc, h⟩ := hl
  have ha : 0 < area d := by
    obtain ⟨r,hr⟩ := prices_nonempty d
    have hp := recovery_bound hu h r hr
    by_contra! ha
    rw [le_antisymm ha (area_nonneg d), mul_zero] at hp
    exact hc.not_ge hp
  exact ⟨c / area d, div_pos hc ha, fun r hr => (div_le_iff₀ ha).mpr (recovery_bound hu h r hr)⟩

theorem tension_positive (hl : CoarseBound d) (hu : Recovery d) : 0 < sigma d := by
  obtain ⟨b,hb,h⟩ := cell_floor hl hu
  exact hb.trans_le (le_csInf (prices_nonempty d) h)

theorem upper_of_recovery (hu : Recovery d) : Upper d := by
  intro ε he
  have ha := area_nonneg d
  have he' := half_pos he
  let δ := (ε/2) / (area d + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨r, hr, hnear⟩ := exists_lt_of_csInf_lt (prices_nonempty d)
    (show sInf (cellPrices d) < sigma d + δ from lt_add_of_pos_right _ hd)
  have hmul : δ * (area d + 1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have happrox := mul_le_mul_of_nonneg_right hnear.le ha
  filter_upwards [hu r hr _ he'] with n hn
  unfold surfaceTerm
  linarith only [hn, happrox, hd, hmul]

theorem tension_of_recovery (hl : CoarseBound d) (hu : Recovery d)
    (hw : (bare d).price 1 ≤ wallCost d) : Tension d := by
  obtain ⟨b,_,hb⟩ := cell_floor hl hu
  exact ⟨tension_positive hl hu,
    (csInf_le (show BddBelow (cellPrices d) from ⟨b,hb⟩)
      (show (bare d).price 1 ∈ cellPrices d from ⟨bare d,1,le_rfl,bare_cell d 1,rfl⟩)).trans hw⟩

end RoundDrop
