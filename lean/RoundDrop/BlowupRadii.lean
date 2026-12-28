-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Lower

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-- Outer and inner radii for a cube of half-side s. -/
def outer (x : Space d) (s : ℝ) := closedBall x (4*s)
def innerBall (x : Space d) (s : ℝ) := closedBall x (s/2)

lemma outer_tendsto (μ : Measure (Space d)) [IsFiniteMeasure μ] (x : Space d) :
    Tendsto (outer x) (𝓝[>] 0) ((Besicovitch.vitaliFamily μ).filterAt x) := by
  refine (Besicovitch.tendsto_filterAt μ x).comp (f := fun s : ℝ => 4*s) ?_
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Tendsto (fun s : ℝ => 4*s) (𝓝 0) (𝓝 (4*0)) from
      tendsto_const_nhds.mul tendsto_id)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos (by norm_num) hs

/-- A positive function bounded above near zero cannot more than double
at every step of a geometric progression towards zero. -/
private theorem slow_steps (f : ℝ → ℝ) {M : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f s ∧ f s ≤ M) :
    ∃ᶠ s in 𝓝[>] (0 : ℝ), f (s/8) ≤ 2 * f s := by
  by_contra hn
  rw [not_frequently] at hn
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.and hn)
  have hb (n : ℕ) (s : ℝ) (hs : s ∈ Set.Ioo 0 a) : 2^n * f s ≤ M := by
    induction n generalizing s with
    | zero => simpa using (hsub hs).1.2
    | succ n ih =>
      have ht : s/8 ∈ Set.Ioo 0 a := by
        obtain ⟨h₁,h₂⟩ := hs
        constructor <;> linarith
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (le_of_not_ge (hsub hs).2)
        (by positivity)).trans (ih _ ht)
  have hs : a/2 ∈ Set.Ioo 0 a := ⟨half_pos ha, half_lt_self ha⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / f (a/2)) (by norm_num : (1:ℝ) < 2)
  exact (hb n _ hs).not_gt ((div_lt_iff₀ (hsub hs).1.1).mp hn)

lemma ratio_limit (ρ μ : Measure (Space d)) [IsLocallyFiniteMeasure ρ] [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, Tendsto (fun s => ρ.real (outer x s) / μ.real (outer x s))
      (𝓝[>] 0) (𝓝 (ρ.rnDeriv μ x).toReal) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_rnDeriv ρ,
    Measure.rnDeriv_lt_top ρ μ] with x hx ht
  simpa only [Function.comp_def, ENNReal.toReal_div, measureReal_def] using
    (ENNReal.tendsto_toReal ht.ne).comp (hx.comp (outer_tendsto μ x))

lemma outer_pos (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < μ.real (outer x s) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_eventually_measure_pos] with x hx
  filter_upwards [(outer_tendsto μ x).eventually hx] with s hs
  exact ENNReal.toReal_pos hs.ne' (measure_ne_top _ _)

/-- The good scales in Step 3. Differentiate Lebesgue measure against μ.
The resulting finite limit rules out persistent faster-than-volume decay. -/
theorem good_scales (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < μ.real (outer x s) ∧
      μ.real (outer x s) ≤ 1024 * μ.real (innerBall x s) := by
  filter_upwards [ratio_limit volume μ, outer_pos μ] with x hx hp
  let f (s : ℝ) := volume.real (outer x s) / μ.real (outer x s)
  have hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f s ∧ f s ≤ (volume.rnDeriv μ x).toReal + 1 := by
    filter_upwards [self_mem_nhdsWithin, hp, hx.eventually_lt_const (lt_add_one _)]
      with s hs hμ h
    refine ⟨div_pos ?_ hμ, h.le⟩
    have hs' : 0 < s := hs
    rw [outer, Measure.addHaar_real_closedBall volume _ (by positivity)]
    exact mul_pos (by positivity) (unit_volume_pos d)
  have hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < μ.real (innerBall x s) := by
    obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
    filter_upwards [Ioo_mem_nhdsGT ha] with s hs
    have ht : s/8 ∈ Set.Ioo 0 a := by
      obtain ⟨h₁,h₂⟩ := hs
      constructor <;> linarith
    have he : innerBall x s = outer x (s/8) := by unfold innerBall outer; ring_nf
    rw [he]
    exact hsub ht
  refine (slow_steps f hf).and_eventually
    ((hp.and hi).and self_mem_nhdsWithin) |>.mono ?_
  rintro s ⟨hs, ⟨hμ, hι⟩, hs'⟩
  have hsp : 0 < s := hs'
  have he : outer x (s/8) = innerBall x s := by unfold innerBall outer; ring_nf
  have hv : 0 < volume.real (innerBall x s) := by
    rw [innerBall, Measure.addHaar_real_closedBall volume _ (by positivity)]
    exact mul_pos (by positivity) (unit_volume_pos d)
  have hv' : volume.real (outer x s) ≤ 512 * volume.real (innerBall x s) := by
    rw [innerBall, outer, Measure.addHaar_real_closedBall volume _ (by positivity),
      Measure.addHaar_real_closedBall volume _ (by positivity), finrank_euclideanSpace_fin,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (unit_volume_pos d).le
    cases d <;> norm_num [Dim.toNat] <;> nlinarith [sq_nonneg s]
  unfold f at hs
  rw [he, ← mul_div_assoc, div_le_div_iff₀ hι hμ] at hs
  refine ⟨hμ, le_of_mul_le_mul_left ?_ hv⟩
  calc
    _ ≤ 2 * volume.real (outer x s) * μ.real (innerBall x s) := hs
    _ ≤ 2 * (512 * volume.real (innerBall x s)) * μ.real (innerBall x s) := by gcongr
    _ = _ := by ring

end RoundDrop.Blowup
