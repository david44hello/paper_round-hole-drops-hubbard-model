-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PhaseShift
public import RoundDrop.ExtractSet

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
open OptimalBalls (vExc dilate)
open Metric
namespace Compact
variable {d : Dim} {j : ℕ} {F : Tuple d j} {c C R : ℝ}

theorem minimizer_control (hb : Size.Bounds d c C) (hx : ExcessBound d) :
    ∃ M : ℝ, 0 < M ∧ ∀ (j : ℕ), 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
      (pureState F).defect Set.univ ≤ M * surfaceScale d j := by
  obtain ⟨b,hb',h⟩ := hx
  refine ⟨C/b,div_pos (hb.pos.trans hb.large) hb',fun j hj F hf => ?_⟩
  have he := h _ (state_of_min hb hj hf).1
  rw [pure_excess hf] at he
  rw [div_mul_eq_mul_div,le_div_iff₀' hb']
  have hi : energyAt d j ≤ kappaConst d * j + C * surfaceScale d j := hb.high j hj
  linarith only [he,hi]

lemma scaled_translation (hs : (pureState F).IsState) {b : Space d} {A : Set (Space d)}
    (hm : MeasurableSet A) (he : physical (stretch d j) b A =ᵐ[volume] phase F) :
    vExc (dilate (stretch d j) A) ≤ (pureState F).defect Set.univ := by
  have h3 := hs.translation_cost (measurable_physical hm _ b)
    (show physical (stretch d j) b A =ᵐ[volume] (pureState F).occupied by rwa [pure_region])
  rw [translation_cost_eq] at h3
  apply h3.trans
  rw [Orbitals.defect,setIntegral_univ]
  refine integral_mono_ae hs.translate_integrable hs.defects_integrable.1 ?_
  filter_upwards [hs.defect_positive] with x h1
  exact le_add_of_nonneg_left (add_nonneg h1 (tsum_nonneg fun i => mul_nonneg (hs.weights i).1
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

variable {N : ℕ → ℕ} {G : ∀ n, Tuple d (N n)} {b : ℕ → Space d}

/-- Global convergence, finite perimeter and exact mass for any
uniformly confined sequence of translated minimizers. -/
theorem phase_compactness (hb : Size.Bounds d c C) (hx : ExcessBound d)
    (ht : Tendsto N atTop atTop) (hj : ∀ i, 1 ≤ N i)
    (hf : ∀ i, Minimizes (whole d) (G i))
    (hR : ∀ i, ∀ᵐ x ∂volume, x ∈ phase (G i) → ‖(stretch d (N i))⁻¹ • (x-b i)‖ ≤ R) :
    ∃ (k : ℕ → ℕ) (E : Set (Space d)), StrictMono k ∧ Profile d E ∧
      Tendsto (fun i => volume (symmDiff (scaledPhase (G (k i)) (b (k i))) E)) atTop (𝓝 0) := by
  choose A hm hA hr hp using fun i => representative (hj i) (hf i) (b i) (hR i)
  obtain ⟨M,_,hM⟩ := minimizer_control hb hx
  have hv (i) : vExc (dilate (stretch d (N i)) (A i)) ≤ M * stretch d (N i)^(d.toNat-1) := by
    rw [stretch_power]
    exact (scaled_translation (state_of_min hb (hj i) (hf i)).1 (hm i) (hp i)).trans
      (hM _ (hj i) _ (hf i))
  obtain ⟨k,E,hk,he,hvE,hper,hc⟩ := compact_sets hm hA (T := stretch d ∘ N)
    (fun n => stretch_pos d (hj n)) ((stretch_large d).comp ht) M hv
  have hvol := volume_convergence (fun i => measure_ne_top_of_subset (hA (k i)) measure_ball_ne_top)
    hvE hc
  have hscale : Tendsto (fun i => volume.real (A i)) atTop (𝓝 (rhoStarConst d)⁻¹) := by
    have hl : Tendsto (fun i => Size.volumeFactor d C * (surfaceScale d (N i) / (N i : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using ((surface_small d).comp ht).const_mul
        (Size.volumeFactor d C)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i =>
      (Real.norm_eq_abs _).trans_le (density_scaling hb (hj i) (hf i) (hp i))) hl
  have hsize : volume.real E = (rhoStarConst d)⁻¹ :=
    tendsto_nhds_unique hvol (hscale.comp hk.tendsto_atTop)
  refine ⟨k,E,hk,⟨he,?_,hper⟩,hc.congr fun i => ?_⟩
  · rw [← hsize,measureReal_def,ENNReal.ofReal_toReal hvE]
  apply measure_congr
  filter_upwards [hr (k i)] with x h
  exact propext (by simp only [Set.mem_symmDiff,h])

end Compact

end RoundDrop
