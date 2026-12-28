-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified from OptimalBalls.Plancherel (Apache License 2.0) for Hilbert-valued functions.
module

public import OptimalBalls.Defs

@[expose] public section
noncomputable section
namespace RoundDrop.Plancherel

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open OptimalBalls
open scoped FourierTransform
variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


/-- A smooth function with compact support is a Schwartz function. -/
private lemma exists_schwartz {u : E d → ℂ} (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ U : SchwartzMap (E d) ℂ, (U : E d → ℂ) = u :=
  ⟨hc.toSchwartzMap hs, rfl⟩


private lemma continuous_fourier_aux {f : E d → H} (h1 : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ (E d)) Real.continuous_fourierChar
    continuous_inner h1

/-- The Fourier transform is self-adjoint, for a Schwartz function and an integrable function. -/
private lemma fourier_flip_aux (G : SchwartzMap (E d) ℂ) {f : E d → H} (h1 : Integrable f) :
    ∫ ξ, 𝓕 (G : E d → ℂ) ξ • f ξ = ∫ x, G x • 𝓕 f x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (E d))
    (μ := (volume : Measure (E d))) (ν := (volume : Measure (E d)))
    Real.continuous_fourierChar continuous_inner G.integrable h1
  rw [flip_innerₗ] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The `L²` Fourier transform of `f ∈ L¹ ∩ L²` is the Fourier integral, almost everywhere. -/
lemma forward_ae {f : E d → H} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp H 2 (volume : Measure (E d))) : E d → H) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) (continuous_fourier_aux h1).locallyIntegrable ?_
  intro g hg hgs
  have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgs.comp_left (by simp)
  have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  obtain ⟨G, hG0⟩ := exists_schwartz hG2 hG1
  have hG : ∀ x, G x = ((g x : ℝ) : ℂ) := by
    intro x
    rw [hG0]
    simp
  have k := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (h2.toLp f)) G
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at k
  have e1 : ∫ x, g x • (𝓕 (h2.toLp f) : Lp H 2 (volume : Measure (E d))) x
      = ∫ x, G x • (𝓕 (h2.toLp f) : Lp H 2 (volume : Measure (E d))) x := by
    simp only [hG, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  have e2 : ∫ x, (𝓕 G : SchwartzMap (E d) ℂ) x • (h2.toLp f : Lp H 2 (volume : Measure (E d))) x
      = ∫ x, 𝓕 (G : E d → ℂ) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have e3 : ∫ x, G x • 𝓕 f x = ∫ x, g x • 𝓕 f x := by
    simp only [hG, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  exact e1.trans (k.symm.trans (e2.trans ((fourier_flip_aux G h1).trans e3)))

private lemma continuous_inverse_aux {f : E d → H} (h1 : Integrable f) : Continuous (𝓕⁻ f) :=
  VectorFourier.fourierIntegral_continuous (L := -innerₗ (E d)) Real.continuous_fourierChar
    (continuous_inner.neg) h1

/-- The inverse Fourier transform is self-adjoint, for a Schwartz function and an integrable function. -/
private lemma inverse_flip_aux (G : SchwartzMap (E d) ℂ) {f : E d → H} (h1 : Integrable f) :
    ∫ ξ, 𝓕⁻ (G : E d → ℂ) ξ • f ξ = ∫ x, G x • 𝓕⁻ f x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ (E d))
    (μ := (volume : Measure (E d))) (ν := (volume : Measure (E d)))
    Real.continuous_fourierChar (continuous_inner.neg) G.integrable h1
  rw [show (-innerₗ (E d)).flip = -innerₗ (E d) by ext x y; simp [real_inner_comm]] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The `L²` inverse transform of `f ∈ L¹ ∩ L²` is the inverse Fourier integral, almost everywhere. -/
lemma inverse_ae {f : E d → H} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕⁻ (h2.toLp f) : Lp H 2 (volume : Measure (E d))) : E d → H) =ᵐ[volume] 𝓕⁻ f := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) (continuous_inverse_aux h1).locallyIntegrable ?_
  intro g hg hgs
  have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgs.comp_left (by simp)
  have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  obtain ⟨G, hG0⟩ := exists_schwartz hG2 hG1
  have hG : ∀ x, G x = ((g x : ℝ) : ℂ) := by
    intro x
    rw [hG0]
    simp
  have k := DFunLike.congr_fun (Lp.fourierInv_toTemperedDistribution_eq (h2.toLp f)) G
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at k
  have e1 : ∫ x, g x • (𝓕⁻ (h2.toLp f) : Lp H 2 (volume : Measure (E d))) x
      = ∫ x, G x • (𝓕⁻ (h2.toLp f) : Lp H 2 (volume : Measure (E d))) x := by
    simp only [hG, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  have e2 : ∫ x, (𝓕⁻ G : SchwartzMap (E d) ℂ) x • (h2.toLp f : Lp H 2 (volume : Measure (E d))) x
      = ∫ x, 𝓕⁻ (G : E d → ℂ) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourierInv_coe]
  have e3 : ∫ x, G x • 𝓕⁻ f x = ∫ x, g x • 𝓕⁻ f x := by
    simp only [hG, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  exact e1.trans (k.symm.trans (e2.trans ((inverse_flip_aux G h1).trans e3)))

end RoundDrop.Plancherel
