-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Replace the reference set in the density discrepancy. -/
theorem transport_discrepancy {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : Integrable f μ) (a : ℝ) (ha : 0 ≤ a)
    (A B : Set X) (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hfa : μ A ≠ ⊤) (hfb : μ B ≠ ⊤) :
    (∫ x, |f x - B.indicator (fun _ => a) x| ∂μ) ≤
      (∫ x, |f x - A.indicator (fun _ => a) x| ∂μ) + a * μ.real (symmDiff A B) := by
  have hsymm_eq : symmDiff A B = (A ∩ Bᶜ) ∪ (B ∩ Aᶜ) := by
    ext x
    simp [Set.mem_symmDiff]
  have hAB : NullMeasurableSet (symmDiff A B) μ := by
    rw [hsymm_eq]
    exact (hA.inter hB.compl).union (hB.inter hA.compl)
  have hsub : symmDiff A B ⊆ A ∪ B := by
    intro x hx
    rcases Set.mem_symmDiff.mp hx with ⟨hxA, _⟩ | ⟨hxB, _⟩
    · exact Or.inl hxA
    · exact Or.inr hxB
  have hfAB : μ (symmDiff A B) ≠ ⊤ := by
    have hle : μ (symmDiff A B) ≤ μ A + μ B :=
      le_trans (measure_mono hsub) (measure_union_le A B)
    intro htop
    rw [htop] at hle
    exact ENNReal.add_ne_top.mpr ⟨hfa, hfb⟩ (top_le_iff.mp hle)
  have h_indA : Integrable (A.indicator (fun _ => a)) μ :=
    (integrable_indicator_iff₀ hA).mpr (integrableOn_const hfa)
  have h_indB : Integrable (B.indicator (fun _ => a)) μ :=
    (integrable_indicator_iff₀ hB).mpr (integrableOn_const hfb)
  have h_indAB : Integrable ((symmDiff A B).indicator (fun _ => a)) μ :=
    (integrable_indicator_iff₀ hAB).mpr (integrableOn_const hfAB)
  have h_absA : Integrable (fun x => |f x - A.indicator (fun _ => a) x|) μ := by
    simpa [Real.norm_eq_abs] using (hf.sub h_indA).norm
  have h_absB : Integrable (fun x => |f x - B.indicator (fun _ => a) x|) μ := by
    simpa [Real.norm_eq_abs] using (hf.sub h_indB).norm
  have h_ptwise : ∀ x, |f x - B.indicator (fun _ => a) x| ≤
      |f x - A.indicator (fun _ => a) x| + (symmDiff A B).indicator (fun _ => a) x := by
    intro x
    have h_ind_eq :
        |A.indicator (fun _ => a) x - B.indicator (fun _ => a) x| =
          (symmDiff A B).indicator (fun _ => a) x := by
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
        simp [Set.mem_symmDiff, hxA, hxB, abs_of_nonneg ha]
    rw [← h_ind_eq]
    exact abs_sub_le (f x) (A.indicator (fun _ => a) x) (B.indicator (fun _ => a) x)
  have h_intAB :
      (∫ x, (symmDiff A B).indicator (fun _ => a) x ∂μ) = a * μ.real (symmDiff A B) := by
    rw [integral_indicator₀ hAB]
    simp only [setIntegral_const, smul_eq_mul]
    exact mul_comm _ _
  calc
    (∫ x, |f x - B.indicator (fun _ => a) x| ∂μ)
      ≤ ∫ x, (|f x - A.indicator (fun _ => a) x| + (symmDiff A B).indicator (fun _ => a) x) ∂μ :=
        integral_mono h_absB (h_absA.add h_indAB) h_ptwise
    _ = (∫ x, |f x - A.indicator (fun _ => a) x| ∂μ) +
          ∫ x, (symmDiff A B).indicator (fun _ => a) x ∂μ :=
        integral_add h_absA h_indAB
    _ = (∫ x, |f x - A.indicator (fun _ => a) x| ∂μ) + a * μ.real (symmDiff A B) := by
        rw [h_intAB]

end RoundDrop
