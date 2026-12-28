-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Set

theorem cube_slice {n : ℕ} (a : Fin n) (f : ℝ → ℝ) :
    (∫ x in {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| < 1}, f (x a)) =
      (∫ t in Set.Ioo (-1:ℝ) 1, f t) * 2^(n-1) := by
  set Q : Set (EuclideanSpace ℝ (Fin n)) := {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| < 1} with hQ_def
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hQ : Q = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.pi Set.univ (fun _ => Set.Ioo (-1 : ℝ) 1) := by
    ext x
    simp [hQ_def, abs_lt]
  have hm : MeasurableSet Q := by
    rw [hQ]
    exact hmp.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  let g : Fin n → ℝ → ℝ := fun i =>
    (Set.Ioo (-1 : ℝ) 1).indicator (if i = a then f else fun _ => (1 : ℝ))
  have e : Q.indicator (fun x => f (x a)) = fun x => ∏ i, g i (x i) := by
    funext x
    by_cases hx : x ∈ Q
    · rw [Set.indicator_apply, ite_eq_left hx]
      have hx' : ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1 := by
        simp only [hQ_def, mem_ofPred_eq] at hx
        intro i
        exact mem_Ioo.mpr (abs_lt.mp (hx i))
      have hga : g a (x a) = f (x a) := by
        dsimp only [g]
        rw [Set.indicator_apply, ite_eq_left (hx' a), ite_eq_left rfl]
      have hgne : ∀ i ∈ Finset.univ.erase a, g i (x i) = 1 := by
        intro i hi
        have hia : i ≠ a := Finset.ne_of_mem_erase hi
        dsimp only [g]
        rw [Set.indicator_apply, ite_eq_left (hx' i), ite_eq_right hia]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (x i)) (Finset.mem_univ a),
        hga, Finset.prod_eq_one hgne, mul_one]
    · rw [Set.indicator_apply, ite_eq_right hx]
      have hne : ∃ i, x i ∉ Set.Ioo (-1 : ℝ) 1 := by
        by_contra h
        apply hx
        simp only [hQ_def, mem_ofPred_eq]
        intro i
        have hi : x i ∈ Set.Ioo (-1 : ℝ) 1 := by
          by_contra hi
          exact h ⟨i, hi⟩
        exact abs_lt.mpr (mem_Ioo.mp hi)
      obtain ⟨i, hi⟩ := hne
      have hgi : g i (x i) = 0 := by
        dsimp only [g]
        rw [Set.indicator_apply, ite_eq_right hi]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => g j (x j)) (Finset.mem_univ i),
        hgi, zero_mul]
  have h2 := hmp.integral_comp' (fun z : Fin n → ℝ => ∏ i, g i (z i))
  rw [← integral_indicator hm, e]
  refine h2.trans ?_
  rw [integral_fintype_prod_volume_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hga_int : (∫ t : ℝ, g a t) = ∫ t in Set.Ioo (-1 : ℝ) 1, f t := by
    dsimp only [g]
    rw [ite_eq_left rfl, integral_indicator measurableSet_Ioo]
  have hgi_int : ∀ i ∈ Finset.univ.erase a, (∫ t : ℝ, g i t) = (2 : ℝ) := by
    intro i hi
    have hia : i ≠ a := Finset.ne_of_mem_erase hi
    have hle : (-1 : ℝ) ≤ 1 := by norm_num
    dsimp only [g]
    rw [ite_eq_right hia, integral_indicator measurableSet_Ioo]
    simp only [setIntegral_const, Real.volume_real_Ioo_of_le hle, smul_eq_mul]
    norm_num
  rw [hga_int, Finset.prod_congr rfl hgi_int, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

end RoundDrop
