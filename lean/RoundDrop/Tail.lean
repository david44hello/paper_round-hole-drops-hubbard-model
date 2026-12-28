-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Band
public import RoundDrop.Plancherel

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open FourierTransform
variable {d : Dim}

lemma wave_norm {f : Space d → Spinor} {v : Wave d} (hf : (v : Space d → Spinor) =ᵐ[volume] f) :
    ‖v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hk : (↑(‖v‖^2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hk, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  simp [hx, inner_self_eq_norm_sq_to_K]

lemma band_indicator {μ : ℝ} (hm : 0 < μ) {v : Space d → Spinor}
    (hv : MemLp v 2 volume) : Integrable ((band d μ).indicator v) volume := by
  haveI : IsFiniteMeasure (volume.restrict (band d μ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (band_finite hm).lt_top⟩
  exact (integrable_indicator_iff (band_measurable d μ)).mpr
    ((hv.mono_measure Measure.restrict_le_self).integrable one_le_two)

lemma wave_diff {f : Space d → Spinor} {v w : Wave d} {g : Space d → Spinor}
    (hv : (v : Space d → Spinor) =ᵐ[volume] f) (hw : (w : Space d → Spinor) =ᵐ[volume] g) :
    (((v-w : Wave d) : Space d → Spinor) =ᵐ[volume] fun x => f x - g x) := by
  exact (Lp.coeFn_sub v w).trans (hv.sub hw)

/-- Plancherel for the high-frequency error of the cut at μ. -/
theorem partial_error {μ : ℝ} (hm : 0 < μ) {f : Space d → Spinor}
    (hi : Integrable f volume) (hl : MemLp f 2 volume) :
    MemLp (fun x => f x - partialWave μ f x) 2 volume ∧
    (∫ x, ‖f x - partialWave μ f x‖^2) =
      ∫ ξ in (band d μ)ᶜ, ‖𝓕 f ξ‖^2 := by
  have he := Plancherel.forward_ae hi hl
  have ht : MemLp (𝓕 f) 2 volume := MemLp.ae_eq he (Lp.memLp _)
  have hB := band_measurable d μ
  have hb := ht.indicator hB.nullMeasurableSet
  have hw := Plancherel.inverse_ae (band_indicator hm ht) hb
  have hdiff := wave_diff hl.coeFn_toLp hw
  have hdiff' := wave_diff he hb.coeFn_toLp
  refine ⟨MemLp.ae_eq hdiff (Lp.memLp _), ?_⟩
  have fourier_sub (v w : Wave d) : 𝓕 (v-w) = 𝓕 v - 𝓕 w :=
    map_sub (Lp.fourierTransformₗᵢ (Space d) Spinor) v w
  unfold partialWave
  rw [← wave_norm hdiff, ← Lp.norm_fourier_eq, fourier_sub, fourier_fourierInv_eq,
    wave_norm hdiff', ← integral_indicator hB.compl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ ∈ band d μ <;> simp [hξ]

def hotEnergy (f : Space d → Spinor) :=
  ∫ ξ, max (OptimalBalls.kin ξ - kappaConst d) 0 * ‖𝓕 f ξ‖^2

theorem partial_estimate {t : ℝ} (ht : 0 < t) {f : Space d → Spinor}
    (hi : Integrable f volume) (hl : MemLp f 2 volume)
    (hg : Integrable (fun ξ => max (OptimalBalls.kin ξ - kappaConst d) 0 * ‖𝓕 f ξ‖^2) volume) :
    t * (∫ x, ‖f x - partialWave (kappaConst d + t) f x‖^2) ≤ hotEnergy f := by
  have hm := add_pos (HubbardSurface.Sec1.kappaConst_pos d) ht
  rw [(partial_error hm hi hl).2, ← integral_indicator (band_measurable d _).compl,
    ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ hg ?_
  · filter_upwards with ξ
    exact mul_nonneg ht.le (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  · filter_upwards with ξ
    by_cases h : ξ ∈ band d (kappaConst d + t)
    · rw [Set.indicator_of_notMem (not_not.mpr h), mul_zero]
      exact mul_nonneg (le_max_right _ _) (sq_nonneg _)
    · rw [Set.indicator_of_mem (Set.mem_compl h)]
      have hx := le_of_not_gt (show ¬OptimalBalls.kin ξ < kappaConst d + t from h)
      exact mul_le_mul_of_nonneg_right (le_max_of_le_left (by linarith)) (sq_nonneg _)

end RoundDrop
