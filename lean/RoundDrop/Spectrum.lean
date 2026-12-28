-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Geometry
public import RoundDrop.Steps
public import RoundDrop.Merger

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j m : ℕ}

/-- Energies in the one-particle subspace selected by F. On the occupied
set of the new tuple the common line agrees with the old line. The tuple
already carries the weak derivatives required in the quadratic form. -/
def energiesOn (F : Tuple d j) (m : ℕ) : Set ℝ :=
  {q | ∃ G : Tuple d m, Competitor (whole d) G ∧
    phase G ≤ᵐ[volume] phase F ∧
    (∀ᵐ x ∂volume, x ∈ phase G → project G x = project F x) ∧
    kinetic (whole d) G = q}

/-- Variational characterization by sums of the first m eigenvalues,
including all multiplicities. Indices in Lean start at zero. -/
def Levels (F : Tuple d j) (levels : ℕ → ℝ) : Prop :=
  Monotone levels ∧ ∀ m : ℕ, 1 ≤ m →
    IsGLB (energiesOn F m) (∑ i ∈ Finset.range m, levels i)

def spectra (d : Dim) (j : ℕ) : Set (ℕ → ℝ) :=
  {levels | ∃ F : Tuple d j, Minimizes (whole d) F ∧ Levels F levels}

def SpectralExistence (d : Dim) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F → ∃ levels, Levels F levels

/-- First conclusion of Lemma 7.1, for every fixed integer shift. -/
def LevelLimit (d : Dim) : Prop :=
  ∀ z : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ levels ∈ spectra d n,
    |levels (((n : ℤ) + z).toNat) - kappaConst d| ≤ ε

/-- Second conclusion of Lemma 7.1. A finite set contains exactly the
levels equal to the highest occupied eigenvalue, on either side of j. -/
def Multiplicity (d : Dim) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ levels ∈ spectra d n,
    ∃ S : Finset ℕ, (∀ i, i ∈ S ↔ levels i = levels (n-1)) ∧ (S.card : ℝ) ≤ ε*n

def priceVolume (F : Tuple d j) := aCost d * volume.real (phase F)

lemma competitor_bound (ha : 0 ≤ aCost d) (hα : 0 ≤ alpha d)
    {G : Tuple d m} (hg : Competitor (whole d) G) :
    energyAt d m ≤ energy (whole d) G := by
  apply csInf_le _ (show energy (whole d) G ∈
    {r | ∃ W : Tuple d m, Competitor (whole d) W ∧ energy (whole d) W = r} from ⟨G, hg, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨W, _, rfl⟩
  apply add_nonneg _ (mul_nonneg ha ENNReal.toReal_nonneg)
  apply integral_nonneg
  intro x
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg hα (sq_nonneg _))

theorem trial_levels (ha : 0 ≤ aCost d) (hα : 0 ≤ alpha d)
    {F : Tuple d j} (hf : Minimizes (whole d) F) {levels : ℕ → ℝ}
    (hl : Levels F levels) (hm : 1 ≤ m) :
    energyAt d m - priceVolume F ≤ ∑ i ∈ Finset.range m, levels i := by
  apply (hl.2 m hm).2
  rintro _ ⟨G, hg, hs, _, rfl⟩
  rw [sub_le_iff_le_add]
  refine (competitor_bound ha hα hg).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf.1.2.1 (measure_mono_ae hs)) ha

theorem filled_levels (ha : 0 ≤ aCost d) (hα : 0 ≤ alpha d)
    {F : Tuple d j} (hj : 1 ≤ j) (hf : Minimizes (whole d) F) {levels : ℕ → ℝ}
    (hl : Levels F levels) :
    energyAt d j - priceVolume F = ∑ i ∈ Finset.range j, levels i := by
  refine le_antisymm (trial_levels ha hα hf hl hj) ?_
  have hm : kinetic (whole d) F ∈ energiesOn F j :=
    ⟨F, hf.1, Filter.Eventually.of_forall fun _ => id,
      Filter.Eventually.of_forall fun _ _ => rfl, rfl⟩
  have he : energyAt d j = kinetic (whole d) F + priceVolume F := hf.2.symm
  rw [he, add_sub_cancel_right]
  exact (hl.2 j hj).1 hm

theorem increment_of_levels (ha : 0 ≤ aCost d) (hα : 0 ≤ alpha d)
    (hmin : ∀ n : ℕ, 1 ≤ n → Attained (whole d) n)
    (hs : SpectralExistence d) (hl : LevelLimit d) : FixedIncrement d := by
  apply fixed_increment (energyAt d) (kappaConst d) (spectra d) _ _ _ hl
  · intro n hn
    obtain ⟨F,hf⟩ := hmin n hn
    obtain ⟨levels,hLevels⟩ := hs n hn F hf
    exact ⟨levels,F,hf,hLevels⟩
  · rintro n _ levels ⟨F, _, hLevels⟩
    exact hLevels.1
  · rintro n m hn hm levels ⟨F, hf, hLevels⟩
    linarith only [trial_levels ha hα hf hLevels hm, filled_levels ha hα hn hf hLevels]

theorem uniform_merger (ht : TwoTerms d) : UniformMerger d :=
  merger_uniform (energyAt d) (kappaConst d) (surfaceTerm d) (power d) (power_pos d) ht

/-- Both parts of Corollary 1.3 from the energy limit and the nearby-level limit. -/
theorem binding_of_limits (ha : 0 ≤ aCost d) (hα : 0 ≤ alpha d)
    (hmin : ∀ n : ℕ, 1 ≤ n → Attained (whole d) n)
    (hs : SpectralExistence d) (hl : LevelLimit d) (ht : TwoTerms d) : Binding d :=
  ⟨increment_of_levels ha hα hmin hs hl, uniform_merger ht⟩

end RoundDrop
