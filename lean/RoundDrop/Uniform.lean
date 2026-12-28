-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Hot
public import RoundDrop.LowSpin
public import RoundDrop.PositiveExcess
public import RoundDrop.Loss

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
open scoped FourierTransform
variable {d : Dim} {j : ℕ} {F : Tuple d j}

/-- For rank one spinors there is no extra factor two in this upper
bound. Only the volume of the chosen frequency band appears. -/
theorem band_density (hf : Competitor (whole d) F) {μ : ℝ} (hm : 0 < μ) (x : Space d) :
    ∑ i, ‖partialWave μ (F.value i) x‖^2 ≤ fermiDensity d μ := by
  obtain ⟨g,hg,he,hrep⟩ := band_functional x hm
  have hi (i) := hrep (F.value i) (tupleL1 hf i)
  simp_rw [hi]
  exact (low_spin volume F.value (tupleL2 hf) (tupleOrtho hf) (project F)
    (tupleProjectedLp hf) (tupleProjection hf) (tupleTrace hf) g hg).trans_eq he

def missedDensity (F : Tuple d j) (t : ℝ) (x : Space d) :=
  (1 + t⁻¹) * tailDensity F t x

theorem deviation (hf : Competitor (whole d) F) (he : FiniteHeat F)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    (hδ : (1+t) * fermiDensity d (kappaConst d + t) ≤ rhoStarConst d + η) :
    discrepancy F (phase F) ≤
      rhoStarConst d * volume.real (phase F) - j +
        2*(η*volume.real (phase F) + (1+t⁻¹) / t * (∑ i, hotEnergy (F.value i))) := by
  obtain ⟨hi,hu⟩ := tail_int hf ht he
  have hzero : ∀ᵐ x ∂volume, x ∉ phase F → density F x = 0 := by
    filter_upwards with x hx
    simp [density,zero_off_phase F hx]
  have hn : ∀ᵐ x ∂volume, 0 ≤ missedDensity F t x := by
    filter_upwards with x
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hd : ∀ᵐ x ∂volume, density F x ≤ rhoStarConst d + η + missedDensity F t x := by
    filter_upwards with x
    have hlow := band_density hf (add_pos (kappaConst_pos d) ht) x
    exact (vector_density (fun i => F.value i x)
      (fun i => partialWave (kappaConst d + t) (F.value i) x) ht).trans
        (add_le_add ((mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 1+t)).trans hδ) le_rfl)
  have hm := mass_comparison volume (phase F) (tuple_phase hf) hf.2.1 _ (missedDensity F t)
    (tuple_integrable hf) (hi.const_mul _) hzero hn _ _ hη.le hd
  rw [mass_tuple hf, show (∫ x, missedDensity F t x) = _ from integral_const_mul _ (tailDensity F t)] at hm
  have hb := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1+t⁻¹)/t)
  rw [← mul_assoc, div_mul_cancel₀ _ ht.ne'] at hb
  exact hm.trans (by gcongr)

/-- The density part of Lemma 7.3 follows directly from high-frequency
leakage and the volume estimate, without subdividing space into cubes. -/
theorem uniform_of_heat (h : HighBound d) (hv : DensityVolume d) : UniformDensity d := by
  obtain ⟨C,hC,hH⟩ := h
  obtain ⟨B,hB,hV⟩ := hv
  have hρ := rhoStarConst_pos d
  intro ε he
  let η := ε / 4 * rhoStarConst d
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨t,ht,hδ⟩ := density_tolerance d hη
  let K := B + ε/2 * B + 2*((1+t⁻¹)/t)*C
  have hK : 0 < K := by unfold K; positivity
  have hs := (surface_small d).eventually_lt_const (by positivity : 0 < ε/2/K)
  filter_upwards [hs, eventually_ge_atTop 1] with n hs' hn
  intro F hf
  have hj : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hsmall : K * surfaceScale d n ≤ ε/2 * n := by
    rw [div_lt_div_iff₀ hj hK] at hs'
    rw [mul_comm K]
    exact hs'.le
  obtain ⟨hfin,hq⟩ := hH n hn F hf
  have he' := deviation hf.1 hfin ht hη hδ
  have hvol := hV n hn F hf
  have hv' := mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ ε/4)
  have hq' := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (1+t⁻¹)/t)
  refine he'.trans ?_
  unfold η
  unfold K at hsmall
  linarith only [hvol,hv',hq',hsmall]

end RoundDrop
