-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Geometry
public import HubbardRegion.Gram.Integral

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Ortho
variable {d : Dim} {j : ℕ} {F : Tuple d j}

theorem tupleL2 (hf : Competitor (whole d) F) (i : Fin j) :
    MemLp (F.value i) 2 volume := (hf.1.1 i).1

theorem tupleL1 (hf : Competitor (whole d) F) (i : Fin j) :
    Integrable (F.value i) volume := by
  have h := phase_nullMeasurable hf.1.1
  have hz : F.value i = (phase F).indicator (F.value i) := by
    ext x
    by_cases hs : x ∈ phase F
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, zero_off_phase F hs i]
  haveI : IsFiniteMeasure (volume.restrict (phase F)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hf.2.1.lt_top⟩
  rw [hz]
  exact (integrable_indicator_iff₀ (show NullMeasurableSet (phase F) volume from h)).mpr
    (((tupleL2 hf i).mono_measure Measure.restrict_le_self).integrable one_le_two)

theorem tupleOrtho (hf : Competitor (whole d) F) :
    Orthonormal ℂ (fun i => (tupleL2 hf i).toLp (F.value i)) := by
  rw [orthonormal_iff_ite]
  intro i k
  have he : (∫ x, ⟪F.value i x, F.value k x⟫_ℂ) = if i=k then (1:ℂ) else 0 := by
    change gram (whole d) F i k = _
    rw [hf.1.2.1, Matrix.one_apply]
  rw [MeasureTheory.L2.inner_def, ← he]
  apply integral_congr_ae
  filter_upwards [(tupleL2 hf i).coeFn_toLp, (tupleL2 hf k).coeFn_toLp] with x hi hk
  rw [hi,hk]

theorem tupleProjection (hf : Competitor (whole d) F) :
    ∀ᵐ x ∂volume, ∀ i v, ⟪project F x v, F.value i x⟫_ℂ = ⟪v,F.value i x⟫_ℂ := by
  filter_upwards [hf.1.2.2] with x hx
  intro i v
  by_cases hs : x ∈ phase F
  · obtain ⟨_,h⟩ := hx
    obtain ⟨w,hw,hl⟩ := line_unit hs h
    obtain ⟨z,hz⟩ := hl i
    rw [projected_unit hs hw hl, hz, inner_smul_right, inner_smul_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hw, inner_conj_symm]
    simp
  · simp [zero_off_phase F hs i]

theorem tupleTrace (hf : Competitor (whole d) F) :
    ∀ᵐ x ∂volume, ∀ c : ℂ, (∑ a : Fin 2,
      ‖project F x (c • EuclideanSpace.single a 1)‖^2) ≤ ‖c‖^2 := by
  filter_upwards [hf.1.2.2] with x hx
  intro c
  by_cases hs : x ∈ phase F
  · obtain ⟨_,h⟩ := hx
    obtain ⟨w,hw,hl⟩ := line_unit hs h
    simp_rw [projected_unit hs hw hl, norm_smul, hw, mul_one, inner_smul_right,
      EuclideanSpace.inner_single_right, one_mul, norm_mul, RCLike.norm_conj, mul_pow]
    rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hw]
    simp
  · simp [project,zero_off_phase F hs,sq_nonneg]

theorem tupleProjectedLp (hf : Competitor (whole d) F) (v : Space d → Spinor)
    (hv : MemLp v 2 volume) : MemLp (fun x => project F x (v x)) 2 volume :=
  projected_memLp hf.1.1 hv

end RoundDrop
