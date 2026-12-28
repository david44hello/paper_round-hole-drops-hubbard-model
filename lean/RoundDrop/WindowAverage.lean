-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PhaseShift

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Metric
open OptimalBalls (translate volume_translate)
variable {d : Dim} {A : Set (Space d)} {r δ L M : ℝ}
  {f : Space d → ℝ}

lemma recenter (x : Space d) (r : ℝ) (f : Space d → ℝ) :
    (∫ s in ball x r, f s) = ∫ z in ball (0 : Space d) r, f (x+z) := by
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self ((ball x r).indicator f) x]
  apply integral_congr_ae
  filter_upwards with z
  have h : x+z ∈ ball x r ↔ z ∈ ball (0:Space d) r := by
    simp [mem_ball,dist_eq_norm]
  by_cases hz : z ∈ ball (0 : Space d) r
  · rw [Set.indicator_of_mem (h.mpr hz),Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem (mt h.mp hz),Set.indicator_of_notMem hz]

lemma missing_bound (hA : MeasurableSet A) (hfin : volume A ≠ ⊤)
    (z : Space d) :
    (∫ x in A, Aᶜ.indicator (fun _ => (1:ℝ)) (x+z)) ≤
      volume.real (symmDiff A (translate A (-z))) := by
  have he : (fun x => Aᶜ.indicator (fun _ => (1:ℝ)) (x+z)) =
      (translate A (-z))ᶜ.indicator (fun _ => (1:ℝ)) := by
    funext x
    have ht : x ∈ (translate A (-z))ᶜ ↔ x+z ∈ Aᶜ := by simp [OptimalBalls.translate]
    by_cases hz : x+z ∈ Aᶜ
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (ht.mpr hz)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt ht.mp hz)]
  have hm : MeasurableSet (translate A (-z)) := (measurable_id.sub_const (-z)) hA
  rw [he,setIntegral_indicator hm.compl,setIntegral_const,smul_eq_mul,mul_one]
  apply ENNReal.toReal_mono (measure_symmDiff_ne_top hfin (by rw [volume_translate]; exact hfin))
  exact measure_mono fun _ h => Or.inl h

/-- Integrate over ball centers in A, then over displacements. -/
lemma average_ball (hfin : volume A ≠ ⊤)
    (hi : Integrable (Function.uncurry (fun x z : Space d => f (x+z)))
      ((volume.restrict A).prod (volume.restrict (ball 0 r))))
    (h : ∀ z ∈ ball (0 : Space d) r, (∫ x in A, f (x+z)) ≤ L) :
    IntegrableOn (fun x => ∫ s in ball x r, f s) A volume ∧
    (∫ x in A, ∫ s in ball x r, f s) ≤ volume.real (ball (0 : Space d) r) * L := by
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball 0 r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hfin
  have he : (fun x => ∫ s in ball x r, f s) =
      fun x => ∫ z in ball (0 : Space d) r, f (x+z) := funext fun x => recenter x r f
  rw [he,integral_integral_swap hi]
  refine ⟨hi.integral_prod_left,?_⟩
  have ht : (∫ z in ball (0 : Space d) r, ∫ x in A, f (x+z)) ≤
      ∫ _z in ball (0 : Space d) r, L :=
    integral_mono_ae hi.integral_prod_right (integrable_const _)
      ((ae_restrict_mem measurableSet_ball).mono h)
  simpa only [setIntegral_const,smul_eq_mul] using ht

/-- No cube decomposition is needed: the sum of the missing volume and
the defect has small mean on occupied centers. -/
theorem full_ball (hA : MeasurableSet A) (hfin : volume A ≠ ⊤)
    (hi : Integrable f volume) (hn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hM : (∫ x, f x) ≤ M)
    (hL : ∀ z : Space d, ‖z‖ < r → volume.real (symmDiff A (translate A z)) ≤ L)
    (hsmall : volume.real (ball (0 : Space d) r) * (M+L) < volume.real A * δ) :
    ∃ x : Space d, (∫ s in ball x r, f s) ≤ δ ∧ volume (ball x r \ A) ≤ ENNReal.ofReal δ := by
  let D := ball (0 : Space d) r
  let ν := (volume : Measure (Space d)).restrict D
  let μ := volume.restrict A
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have ht : Integrable (Function.uncurry (fun x z : Space d => f (x+z))) (μ.prod ν) := by
    have hh := (measurePreserving_add_prod volume ν).integrable_comp_of_integrable (hi.comp_fst ν)
    exact hh.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hu (z : Space d) : (∫ x in A, f (x+z)) ≤ M := by
    have hz := measurePreserving_add_right (volume : Measure (Space d)) z
    refine (setIntegral_le_integral (hz.integrable_comp_of_integrable hi)
      (hz.quasiMeasurePreserving.ae hn)).trans ?_
    change (∫ x, f (x+z)) ≤ M
    rwa [integral_add_right_eq_self f z]
  obtain ⟨hi₁,h₁⟩ := average_ball (r := r) (f := f) hfin ht (fun z _ => hu z)
  let m := Aᶜ.indicator (fun _ => (1:ℝ))
  have hm : Integrable (Function.uncurry (fun x z : Space d => m (x+z))) (μ.prod ν) := by
    have hm' : Measurable m := measurable_const.indicator hA.compl
    refine (integrable_const (1:ℝ)).mono' (hm'.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x.1+x.2 ∈ A <;> simp [Function.uncurry,m,hx]
  obtain ⟨hi₂,h₂⟩ := average_ball (r := r) (f := m) hfin hm (fun z hz =>
    (missing_bound hA hfin z).trans (hL (-z) (by simpa [Metric.mem_ball] using hz)))
  have h₃ : ∃ x : Space d, (∫ s in ball x r, f s) + (∫ s in ball x r, m s) < δ := by
    by_contra! hc
    have hc' : (∫ _x in A, δ) ≤ ∫ x in A, (∫ s in ball x r, f s) + ∫ s in ball x r, m s :=
      integral_mono (integrableOn_const hfin) (hi₁.add hi₂) hc
    rw [setIntegral_const,smul_eq_mul,integral_add hi₁ hi₂] at hc'
    linarith only [hsmall,h₁,h₂,hc']
  obtain ⟨x,hx⟩ := h₃
  have he : (∫ s in ball x r, m s) = volume.real (ball x r \ A) := by
    unfold m
    rw [setIntegral_indicator hA.compl,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [he] at hx
  have hp : 0 ≤ ∫ s in ball x r, f s := integral_nonneg_of_ae (ae_restrict_of_ae hn)
  refine ⟨x,(le_add_of_nonneg_right measureReal_nonneg).trans hx.le,?_⟩
  exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top measure_ball_ne_top
    (measure_mono Set.sdiff_subset)) (by linarith [measureReal_nonneg (μ := volume) (s := ball x r \ A)])).mpr
    ((le_add_of_nonneg_left hp).trans hx.le)

end RoundDrop.SpectralWindow
