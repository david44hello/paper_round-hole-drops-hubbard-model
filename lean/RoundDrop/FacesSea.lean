-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesBasis
public import RoundDrop.Band

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set SpinFrame HubbardSurface.Sec1
open scoped Classical FourierTransform

variable {d : Dim} {ι : Type} {A : Set (Space d)} {c : Layer d}

def packet (c : Layer d) (ξ x : Space d) : Spinor :=
  star ((Real.fourierChar (-⟪x,ξ⟫_ℝ) : Circle) : ℂ) • (c.ψ x • baseSpinor c.p)

lemma packet_norm (hc : c.Valid) (ξ x : Space d) : ‖packet c ξ x‖ = c.ψ x := by
  simp [packet,norm_smul,baseSpinor_norm hc.unit,abs_of_nonneg (hc.range x).1]

lemma profile_mem (hc : c.Valid) (hcs : HasCompactSupport c.ψ) : MemLp c.ψ 2 volume := by
  obtain ⟨_,hl⟩ := hc.lip
  exact hl.continuous.memLp_of_hasCompactSupport hcs

lemma packet_mem (hc : c.Valid) (hcs : HasCompactSupport c.ψ) (ξ : Space d) :
    MemLp (packet c ξ) 2 volume := by
  have hz : Continuous fun x : Space d => ((Real.fourierChar (-⟪x,ξ⟫_ℝ) : Circle) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  obtain ⟨_,hl⟩ := hc.lip
  exact (profile_mem hc hcs).mono
    (hz.star.smul (hl.continuous.smul continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [packet_norm hc, Real.norm_eq_abs]; exact le_abs_self _)

lemma packet_fourier (hc : c.Valid) {f : Space d → Spinor}
    (hi : Integrable (fun x => c.ψ x • f x) volume) (ξ : Space d) :
    ‖pauliProject c.p (𝓕 (fun x => c.ψ x • f x) ξ)‖ =
      ‖∫ x, ⟪packet c ξ x,f x⟫_ℂ‖ := by
  rw [baseSpinor_pauliProject hc.unit,norm_smul,baseSpinor_norm hc.unit,mul_one,
    Real.fourier_eq,← integral_inner ((Real.fourierIntegral_convergent_iff ξ).mpr hi)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [packet,Circle.smul_def,inner_smul_right,inner_smul_left,starRingEnd_apply,star_star,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (c.ψ x) (f x),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (c.ψ x) (baseSpinor c.p),
    inner_smul_right,inner_smul_left,RCLike.ofReal_eq_complex_ofReal,
    starRingEnd_apply,Complex.star_def,Complex.conj_ofReal]

private lemma integrate_constant {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [Countable ι] {F : ι → X → ℝ} {a : ℝ}
    (hn : ∀ i x, 0 ≤ F i x) (hi : ∀ i, Integrable (F i) μ)
    (hs : ∀ x, HasSum (fun i => F i x) a) :
    HasSum (fun i => ∫ x, F i x ∂μ) (μ.real univ * a) := by
  have hb : Summable (fun i => ∫ x, F i x ∂μ) := by
    refine summable_of_sum_le (fun i => integral_nonneg (hn i)) (c := ∫ _ : X, a ∂μ) fun t => ?_
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    exact integral_mono (integrable_finsetSum _ fun i _ => hi i) (integrable_const _)
      fun x => ((hs x).summable.sum_le_tsum t (fun i _ => hn i x)).trans_eq (hs x).tsum_eq
  have h := hasSum_integral_of_summable_integral_norm hi
    (by simpa only [Real.norm_of_nonneg (hn _ _)] using hb)
  simp_rw [fun x => (hs x).tsum_eq, integral_const,smul_eq_mul] at h
  exact h

def intensity (c : Layer d) (f : Space d → Spinor) (ξ : Space d) :=
  ‖pauliProject c.p (𝓕 (fun x => c.ψ x • f x) ξ)‖^2

lemma sea_trace (B : HilbertBasis ι ℂ (Wave d)) (hc : c.Valid)
    (hcs : HasCompactSupport c.ψ) (hA : MeasurableSet A) :
    HasSum (fun i => ∫ ξ in band d (kappaConst d), intensity c (localTest A (B i)) ξ)
      (rhoStarConst d * ∫ x in A, c.ψ x ^ 2) := by
  have _ := countable_basis B
  obtain ⟨_,hl⟩ := hc.lip
  have hi (i) : Integrable (fun x => c.ψ x • localTest A (B i) x) volume :=
    ((localTest_mem hA (B i)).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hl.continuous hcs
  have hint (i) : IntegrableOn (intensity c (localTest A (B i))) (band d (kappaConst d)) volume := by
    have hf : Continuous (𝓕 (fun x => c.ψ x • localTest A (B i) x)) :=
      VectorFourier.fourierIntegral_continuous (L := innerₗ (Space d))
        Real.continuous_fourierChar continuous_inner (hi i)
    have hct : Continuous (intensity c (localTest A (B i))) :=
      (Smooth.proj_smooth.continuous.comp ((continuous_const (y := c.p)).prodMk hf)).norm.pow 2
    rw [band_eq (kappaConst_pos d)]
    exact (hct.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hx (ξ) : HasSum (fun i => intensity c (localTest A (B i)) ξ) (∫ x in A, c.ψ x ^ 2) := by
    have h := local_parseval B hA (packet_mem hc hcs ξ)
    simp_rw [packet_norm hc] at h
    simp_rw [intensity, fun i => packet_fourier hc (hi i)]
    exact h
  have _ : IsFiniteMeasure (volume.restrict (band d (kappaConst d))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (band_finite (kappaConst_pos d)).lt_top⟩
  have ht := integrate_constant (F := fun i => intensity c (localTest A (B i)))
    (fun _ _ => sq_nonneg _) hint hx
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,band_volume d (kappaConst_pos d)] at ht
  exact ht

end Faces
end RoundDrop
