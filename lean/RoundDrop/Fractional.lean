-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Fill the cheapest m states from a finite list with fractional occupations. -/
theorem fractional_choice (S : Finset ℕ) (f w : ℕ → ℝ)
    (hw : ∀ i ∈ S, w i ∈ Set.Icc (0:ℝ) 1) (hf : ∀ i ∈ S, 0 ≤ f i)
    (m : ℕ) (hm : (m:ℝ) ≤ ∑ i ∈ S, w i) :
    ∃ A ⊆ S, A.card = m ∧ ∑ i ∈ A, f i ≤ ∑ i ∈ S, w i * f i := by
  induction m generalizing S f with
  | zero =>
    refine ⟨∅, Finset.empty_subset S, Finset.card_empty, ?_⟩
    rw [Finset.sum_empty]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).1 (hf i hi)
  | succ m ih =>
    have hSne : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with rfl | h
      · exfalso
        rw [Finset.sum_empty] at hm
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        linarith
      · exact h
    obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image f hSne
    let S' : Finset ℕ := S.erase i₀
    have hSw : w i₀ + ∑ j ∈ S', w j = ∑ i ∈ S, w i :=
      Finset.add_sum_erase S w hi₀
    have hSwf : w i₀ * f i₀ + ∑ j ∈ S', w j * f j = ∑ i ∈ S, w i * f i :=
      Finset.add_sum_erase S (fun i => w i * f i) hi₀
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    have hm' : (m : ℝ) ≤ ∑ j ∈ S', w j := by
      have hwi₀ : w i₀ ≤ 1 := (hw i₀ hi₀).2
      linarith
    have hw' : ∀ j ∈ S', w j ∈ Set.Icc (0 : ℝ) 1 :=
      fun j hj => hw j (Finset.mem_erase.mp hj).2
    have hf' : ∀ j ∈ S', 0 ≤ f j - f i₀ :=
      fun j hj => sub_nonneg.mpr (hmin j (Finset.mem_erase.mp hj).2)
    obtain ⟨A', hA'S', hA'card, hA'sum⟩ := ih S' (fun j => f j - f i₀) hw' hf' hm'
    have hi₀A' : i₀ ∉ A' := fun h => (Finset.mem_erase.mp (hA'S' h)).1 rfl
    refine ⟨insert i₀ A', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hi₀
      · exact (Finset.mem_erase.mp (hA'S' hj')).2
    · simp [hi₀A', hA'card]
    · have hA'_sub : ∑ j ∈ A', (f j - f i₀) = (∑ j ∈ A', f j) - (m : ℝ) * f i₀ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hA'card, nsmul_eq_mul]
      have hS'_sub : ∑ j ∈ S', w j * (f j - f i₀) =
          (∑ j ∈ S', w j * f j) - (∑ j ∈ S', w j) * f i₀ := by
        calc ∑ j ∈ S', w j * (f j - f i₀)
            = ∑ j ∈ S', (w j * f j - w j * f i₀) :=
              Finset.sum_congr rfl fun j _ => mul_sub (w j) (f j) (f i₀)
          _ = (∑ j ∈ S', w j * f j) - ∑ j ∈ S', w j * f i₀ := by rw [Finset.sum_sub_distrib]
          _ = (∑ j ∈ S', w j * f j) - (∑ j ∈ S', w j) * f i₀ := by rw [Finset.sum_mul]
      have hmul : ((m + 1 : ℕ) : ℝ) * f i₀ ≤ (∑ i ∈ S, w i) * f i₀ :=
        mul_le_mul_of_nonneg_right hm (hf i₀ hi₀)
      have hSw_mul : (∑ i ∈ S, w i) * f i₀ = w i₀ * f i₀ + (∑ j ∈ S', w j) * f i₀ := by
        rw [← hSw, add_mul]
      have hm1_mul : ((m + 1 : ℕ) : ℝ) * f i₀ = (m : ℝ) * f i₀ + f i₀ := by
        rw [hm1]
        ring
      calc ∑ j ∈ insert i₀ A', f j
          = f i₀ + ∑ j ∈ A', f j := Finset.sum_insert hi₀A'
        _ = ((m + 1 : ℕ) : ℝ) * f i₀ + ∑ j ∈ A', (f j - f i₀) := by linarith
        _ ≤ (∑ i ∈ S, w i) * f i₀ + ∑ j ∈ S', w j * (f j - f i₀) := add_le_add hmul hA'sum
        _ = ∑ i ∈ S, w i * f i := by linarith

/-- For countably many modes and m strictly below the total trace use a finite cutoff. -/
theorem trace_choice (f w : ℕ → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hf : ∀ i, 0 ≤ f i)
    (hws : Summable w) (hfs : Summable (fun i => w i * f i))
    (m : ℕ) (hm : (m:ℝ) < ∑' i, w i) :
    ∃ A : Finset ℕ, (∀ i ∈ A, 0 < w i) ∧ A.card = m ∧
      ∑ i ∈ A, f i ≤ ∑' i, w i * f i := by
  classical
  obtain ⟨S₀, hS₀⟩ := (hws.hasSum.eventually (lt_mem_nhds hm)).exists
  let S : Finset ℕ := S₀.filter (fun i => 0 < w i)
  have hsum_eq : ∑ i ∈ S, w i = ∑ i ∈ S₀, w i := by
    refine Finset.sum_subset (Finset.filter_subset _ S₀) ?_
    intro i hiS₀ hiS
    have hle : w i ≤ 0 := by
      by_contra hlt
      exact hiS (Finset.mem_filter.mpr ⟨hiS₀, not_le.mp hlt⟩)
    exact le_antisymm hle (hw i).1
  have hmS : (m : ℝ) ≤ ∑ i ∈ S, w i := by
    rw [hsum_eq]
    exact le_of_lt hS₀
  obtain ⟨A, hAS, hAcard, hAsum⟩ :=
    fractional_choice S f w (fun i _ => hw i) (fun i _ => hf i) m hmS
  refine ⟨A, fun i hi => (Finset.mem_filter.mp (hAS hi)).2, hAcard, ?_⟩
  refine hAsum.trans ?_
  have hfs_tendsto :
      Tendsto (fun t : Finset ℕ => ∑ i ∈ t, w i * f i) atTop (𝓝 (∑' i, w i * f i)) :=
    hfs.hasSum
  have hle : ∀ᶠ t : Finset ℕ in atTop, ∑ i ∈ S, w i * f i ≤ ∑ i ∈ t, w i * f i := by
    filter_upwards [Filter.eventually_ge_atTop S] with t ht
    exact Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ t from ht)
      (fun i _ _ => mul_nonneg (hw i).1 (hf i))
  exact ge_of_tendsto hfs_tendsto hle

end RoundDrop
