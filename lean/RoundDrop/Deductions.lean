-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Targets
public import RoundDrop.Shape
public import RoundDrop.Transfer
public import RoundDrop.Rounding
public import RoundDrop.Examples
public import RoundDrop.Multiplicity
public import HubbardRegion.Size.Virial
public import HubbardRegion.Size.Induction
public import HubbardRegion.Size.Result
public import HubbardRegion.Large.Result

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1

theorem continuum_lower (d : Dim) : CoarseBound d := by
  obtain ⟨c,C,h⟩ := Size.energy_bounds d
  exact ⟨c,h.pos,h.low⟩

theorem attainment (d : Dim) (j : ℕ) (hj : 1 ≤ j) : Attained (whole d) j :=
  ((HubbardRegion.theorem_1_1 d j hj).1).1

theorem connected (d : Dim) (j : ℕ) (hj : 1 ≤ j) : ConnectedMinimizers (whole d) j :=
  ((HubbardRegion.theorem_1_2 d).1 j hj).1

/-- A nonempty fixed-size problem in each of the two dimensions. -/
theorem one_hole (d : Dim) : ∃ F : Tuple d 1, Minimizes (whole d) F ∧
    0 < energyAt d 1 := by
  obtain ⟨F,hf⟩ := attainment d 1 le_rfl
  obtain ⟨c,hc,h⟩ := continuum_lower d
  exact ⟨F, hf, lt_of_lt_of_le (add_pos (mul_pos (kappaConst_pos d) (by norm_num))
    (mul_pos hc (scale_pos d le_rfl))) (h 1 le_rfl)⟩

variable {d : Dim}

/-- Theorem 1.1 reduced to the two surface estimates, uniform density
and sharp isoperimetry at the given volume. -/
theorem round_from_estimates (hiso : Isoperimetry d) (hr : Recovery d)
    (hl : Lower d) (hd : UniformDensity d) : RoundTheorem d :=
  round_of_profiles (rhoStarConst_pos d) (attainment d) (connected d)
    (lemmas_3_2_3_4_3_5 d) hiso (tension_positive (continuum_lower d) hr)
    (lower_profile hl) (upper_of_recovery hr) hd

/-- The two limits in Corollary 1.3. Only the energy conclusion of
Theorem 1.1 and the near-level conclusion of Lemma 7.1 are used here. -/
theorem binding_from_estimates (hiso : Isoperimetry d) (hr : Recovery d)
    (hl : Lower d) (hs : SpectralExistence d) (he : LevelLimit d) : Binding d :=
  binding_of_limits (exchangeDensity_pos d).le (alpha_pos d).le (attainment d) hs he
    (profile_energy (tension_positive (continuum_lower d) hr) hiso (lower_profile hl)
      (upper_of_recovery hr) (attainment d))

/-- Theorem 1.2 reduced to the projected model. The constant from the
size theorem is passed unchanged. -/
theorem holes_from_projected (hp : ∀ C, SizeConstant d C → ProjectedPositionsAt d C) :
    HolesTheorem d :=
  holes_of_positions (HubbardRegion.theorem_1_5 d) fun C hc =>
    transfer_all (rhoStarConst_pos d) (fun j _ => HubbardRegion.lemma_6_2 d j) (hp C hc)


theorem continuum_order (d : Dim) : SurfaceOrder d := by
  obtain ⟨c,C,h⟩ := Size.energy_bounds d
  refine ⟨C, h.pos.trans h.large, fun j hj => ⟨?_,h.high j hj⟩⟩
  exact (le_add_of_nonneg_right (mul_nonneg h.pos.le (scale_pos d hj).le)).trans (h.low j hj)

theorem scale_inequality (d : Dim) : ScaleInequality d := by
  obtain ⟨C,_,hc⟩ := continuum_order d
  intro m hm G hg r hr
  have h := (hc m hm).1.trans (cost_le (Size.dilated_competitor hg hr))
  rw [Size.energy_scale hg hr] at h
  have hdim : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  rw [hdim, Real.rpow_natCast]
  exact h

theorem volume_share (d : Dim) : VolumeShare d := by
  intro j _ F hf
  have he : 1 - share d = 2 / (d.toReal+2) := by
    cases d <;> norm_num [share,Dim.toReal]
  rw [he]
  exact Size.virial hf

theorem multiplicity_of_levels (hl : LevelLimit d) : Multiplicity d :=
  plateau_negligible (kappaConst_pos d) (exchangeDensity_pos d).le (alpha_pos d).le
    (volume_share d) (scale_inequality d) (continuum_order d) hl

theorem recovery_from_tiling (hf : FaceTrials d) : Recovery d :=
  recovery_of_faces (exchangeDensity_pos d).le (kappaConst_pos d) (continuum_order d)
    (fun j => Size.whole_refill d j) hf

theorem cost_of_separation (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → c * surfaceScale d k ≤ energyAt d k - kappaConst d * k := by
  obtain ⟨c,hc,h⟩ := continuum_lower d
  exact ⟨c,hc,fun k hk => by linarith only [h k hk]⟩

/-- First take the strong-repulsion and expanding-volume limit at fixed
particle count. Only the limiting sequence then has the surface expansion. -/
theorem iterated_energy (ht : TwoTerms d) :
    (∀ j : ℕ, 1 ≤ j → EnergyLimit d j atTop (energyAt d j)) ∧
      Tendsto (normalized d) atTop (𝓝 (surfaceTerm d)) :=
  ⟨fun j hj => ((HubbardRegion.theorem_1_1 d j hj).1).2, ht⟩

end RoundDrop
