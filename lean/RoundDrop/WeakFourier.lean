-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum
public import OptimalBalls.Defs
public import RoundDrop.Plancherel
public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop.WeakFourier

open HubbardCoexistence HubbardFerro HubbardRegion MeasureTheory
open scoped FourierTransform InnerProductSpace

/-! # Hilbert-valued Fourier characterization of weak partial derivatives and `H¹` energy -/

section Hilbert

open Filter Topology
open scoped ContDiff

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The squared `L²` norm of `hu.toLp u` equals the integral of `‖u x‖ ^ 2`. -/
lemma norm_toLp_sq {u : OptimalBalls.E n → H} (hu : MemLp u 2 volume) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have hi : 0 ≤ ∫ x, ‖u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_toLp, hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hi]

/-- Hilbert-valued Plancherel theorem on `ℝ^n` for `f ∈ L¹ ∩ L²`. -/
theorem plancherel {f : OptimalBalls.E n → H}
    (h1 : Integrable f volume) (h2 : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume ∧ (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have hae := RoundDrop.Plancherel.forward_ae h1 h2
  have hF2 : MemLp (𝓕 f) 2 volume := (Lp.memLp (𝓕 (h2.toLp f))).ae_eq hae
  refine ⟨hF2, ?_⟩
  have hLp : hF2.toLp (𝓕 f) = 𝓕 (h2.toLp f) :=
    Lp.ext (hF2.coeFn_toLp.trans hae.symm)
  rw [← norm_toLp_sq hF2, hLp, Lp.norm_fourier_eq, norm_toLp_sq h2]

/-- Hilbert-valued Plancherel theorem for the inverse Fourier transform on `ℝ^n` for `f ∈ L¹ ∩ L²`. -/
theorem plancherel_inv {f : OptimalBalls.E n → H}
    (h1 : Integrable f volume) (h2 : MemLp f 2 volume) :
    MemLp (𝓕⁻ f) 2 volume ∧ (∫ ξ, ‖𝓕⁻ f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have hae := RoundDrop.Plancherel.inverse_ae h1 h2
  have hF2 : MemLp (𝓕⁻ f) 2 volume := (Lp.memLp (𝓕⁻ (h2.toLp f))).ae_eq hae
  refine ⟨hF2, ?_⟩
  have hLp : hF2.toLp (𝓕⁻ f) = 𝓕⁻ (h2.toLp f) :=
    Lp.ext (hF2.coeFn_toLp.trans hae.symm)
  have hnorm : ‖𝓕⁻ (h2.toLp f)‖ = ‖h2.toLp f‖ := by
    rw [← Lp.norm_fourier_eq (𝓕⁻ (h2.toLp f)), FourierTransform.fourier_fourierInv_eq]
  rw [← norm_toLp_sq hF2, hLp, hnorm, norm_toLp_sq h2]

/-- Hilbert-valued Parseval identity on `ℝ^n` for `f, g ∈ L¹ ∩ L²`. -/
theorem parseval {f g : OptimalBalls.E n → H}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ) = ∫ x, ⟪f x, g x⟫_ℂ := by
  have hae_f := RoundDrop.Plancherel.forward_ae hf1 hf2
  have hae_g := RoundDrop.Plancherel.forward_ae hg1 hg2
  have hL : (∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ) = ⟪𝓕 (hf2.toLp f), 𝓕 (hg2.toLp g)⟫_ℂ := by
    rw [L2.inner_def (𝕜 := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [hae_f, hae_g] with ξ hξf hξg
    rw [hξf, hξg]
  have hR : ⟪hf2.toLp f, hg2.toLp g⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ := by
    rw [L2.inner_def (𝕜 := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x hxf hxg
    rw [hxf, hxg]
  exact hL.trans ((Lp.inner_fourier_eq (hf2.toLp f) (hg2.toLp g)).trans hR)

/-- Hilbert-valued weak directional derivative on `ℝ^n`, tested against smooth compactly
supported real scalar functions. -/
def WeakPartialH (v : OptimalBalls.E n) (f g : OptimalBalls.E n → H) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : OptimalBalls.E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • g x) = -(∫ x, (fderiv ℝ φ x v) • f x)

/-- Hilbert-valued `H¹(ℝ^n; H)`: `L²` function and coordinate weak partial derivatives in `L²`. -/
def H1H (f : OptimalBalls.E n → H) (g : Fin n → OptimalBalls.E n → H) : Prop :=
  MemLp f 2 volume ∧ ∀ a, MemLp (g a) 2 volume ∧
    WeakPartialH (EuclideanSpace.single a 1) f (g a)

omit [CompleteSpace H] in
/-- A Hilbert-valued weak directional derivative can be tested against smooth compactly
supported complex scalar functions. -/
lemma weakPartialH_complex_test {v : OptimalBalls.E n} {f g : OptimalBalls.E n → H}
    (hw : WeakPartialH v f g)
    {Ψ : OptimalBalls.E n → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hcΨ : HasCompactSupport Ψ) :
    (∫ x, Ψ x • g x) = -(∫ x, (fderiv ℝ Ψ x v) • f x) := by
  let φ₁ : OptimalBalls.E n → ℝ := fun x => Complex.reCLM (Ψ x)
  let φ₂ : OptimalBalls.E n → ℝ := fun x => Complex.imCLM (Ψ x)
  have hφ₁ : ContDiff ℝ ∞ φ₁ := Complex.reCLM.contDiff.comp hΨ
  have hφ₂ : ContDiff ℝ ∞ φ₂ := Complex.imCLM.contDiff.comp hΨ
  have hcφ₁ : HasCompactSupport φ₁ := hcΨ.comp_left rfl
  have hcφ₂ : HasCompactSupport φ₂ := hcΨ.comp_left rfl
  have hdφ₁ : Continuous (fun x => fderiv ℝ φ₁ x v) :=
    (hφ₁.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ₂ : Continuous (fun x => fderiv ℝ φ₂ x v) :=
    (hφ₂.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcdφ₁ : HasCompactSupport (fun x => fderiv ℝ φ₁ x v) := hcφ₁.fderiv_apply ℝ v
  have hcdφ₂ : HasCompactSupport (fun x => fderiv ℝ φ₂ x v) := hcφ₂.fderiv_apply ℝ v
  have hint_g₁ : Integrable (fun x => φ₁ x • g x) volume :=
    hw.2.1.integrable_smul_left_of_hasCompactSupport hφ₁.continuous hcφ₁
  have hint_g₂ : Integrable (fun x => φ₂ x • g x) volume :=
    hw.2.1.integrable_smul_left_of_hasCompactSupport hφ₂.continuous hcφ₂
  have hint_f₁ : Integrable (fun x => (fderiv ℝ φ₁ x v) • f x) volume :=
    hw.1.integrable_smul_left_of_hasCompactSupport hdφ₁ hcdφ₁
  have hint_f₂ : Integrable (fun x => (fderiv ℝ φ₂ x v) • f x) volume :=
    hw.1.integrable_smul_left_of_hasCompactSupport hdφ₂ hcdφ₂
  have hint_g₂' : Integrable (fun x => Complex.I • (φ₂ x • g x)) volume := hint_g₂.smul Complex.I
  have hint_f₂' : Integrable (fun x => Complex.I • ((fderiv ℝ φ₂ x v) • f x)) volume :=
    hint_f₂.smul Complex.I
  have heq₁ := hw.2.2 φ₁ hφ₁ hcφ₁
  have heq₂ := hw.2.2 φ₂ hφ₂ hcφ₂
  have hsmul (z : ℂ) (w : H) : z • w = z.re • w + Complex.I • (z.im • w) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_comm _ Complex.I, mul_smul]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  have hdecomp_g (x : OptimalBalls.E n) :
      Ψ x • g x = φ₁ x • g x + Complex.I • (φ₂ x • g x) :=
    hsmul (Ψ x) (g x)
  have hdecomp_f (x : OptimalBalls.E n) :
      (fderiv ℝ Ψ x v) • f x =
        (fderiv ℝ φ₁ x v) • f x + Complex.I • ((fderiv ℝ φ₂ x v) • f x) := by
    have hdΨ := (hΨ.differentiable (by simp) x).hasFDerivAt
    have hd₁ : fderiv ℝ φ₁ x v = (fderiv ℝ Ψ x v).re :=
      congrArg (fun L => L v) (Complex.reCLM.hasFDerivAt.comp x hdΨ).fderiv
    have hd₂ : fderiv ℝ φ₂ x v = (fderiv ℝ Ψ x v).im :=
      congrArg (fun L => L v) (Complex.imCLM.hasFDerivAt.comp x hdΨ).fderiv
    rw [hd₁, hd₂]
    exact hsmul (fderiv ℝ Ψ x v) (f x)
  simp_rw [hdecomp_g, hdecomp_f]
  rw [integral_add hint_g₁ hint_g₂',
    integral_add hint_f₁ hint_f₂',
    integral_smul, integral_smul, heq₁, heq₂, smul_neg, neg_add]

/-- If `f` vanishes almost everywhere outside the ball of radius `R`, then any weak
directional derivative `g` of `f` vanishes almost everywhere on the open exterior `{R < ‖x‖}`. -/
lemma ae_zero_of_weakPartialH {v : OptimalBalls.E n} {f g : OptimalBalls.E n → H}
    (hw : WeakPartialH v f g) {R : ℝ}
    (hfR : ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0) :
    ∀ᵐ x ∂volume, R < ‖x‖ → g x = 0 := by
  let U : Set (OptimalBalls.E n) := (Metric.closedBall 0 R)ᶜ
  have hU : IsOpen U := Metric.isClosed_closedBall.isOpen_compl
  have hae : ∀ᵐ x ∂volume, x ∈ U → g x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hw.2.1.locallyIntegrableOn U) ?_
    intro φ hφ hcφ hsub
    rw [hw.2.2 φ hφ hcφ, neg_eq_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hfR] with x hx
    by_cases hxt : x ∈ tsupport φ
    · have hxU : x ∈ U := hsub hxt
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hxU
      simp [hx hxU.le]
    · simp [fderiv_of_notMem_tsupport ℝ hxt]
  filter_upwards [hae] with x hx hlt
  apply hx
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  exact hlt

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Any locally integrable function vanishing almost everywhere outside a bounded ball is
globally integrable. -/
lemma integrable_of_ae_zero {u : OptimalBalls.E n → H}
    (hloc : LocallyIntegrable u volume) {R : ℝ}
    (huR : ∀ᵐ x ∂volume, R ≤ ‖x‖ → u x = 0) :
    Integrable u volume := by
  let K : Set (OptimalBalls.E n) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hintK : Integrable (K.indicator u) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (hloc.integrableOn_isCompact hK)
  refine hintK.congr ?_
  filter_upwards [huR] with x hx
  by_cases hxK : x ∈ K
  · exact Set.indicator_of_mem hxK u
  · rw [Set.indicator_of_notMem hxK]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK
    exact (hx hxK.le).symm

/-- A weak directional derivative of an almost everywhere compactly supported function is
globally integrable. -/
theorem integrable_of_weakPartialH {v : OptimalBalls.E n} {f g : OptimalBalls.E n → H}
    (hw : WeakPartialH v f g)
    (hc : ∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0) :
    Integrable g volume := by
  obtain ⟨R, hfR⟩ := hc
  have hgR : ∀ᵐ x ∂volume, R + 1 ≤ ‖x‖ → g x = 0 := by
    filter_upwards [ae_zero_of_weakPartialH hw hfR] with x hx hle
    exact hx (by linarith)
  exact integrable_of_ae_zero hw.2.1 hgR

/-- For `f` vanishing almost everywhere outside a ball, the Fourier transform of a weak
directional derivative `g` in direction `v` satisfies
`𝓕 g ξ = (2π ⟪ξ, v⟫ i) • 𝓕 f ξ` everywhere. -/
theorem fourier_of_weakPartialH {v : OptimalBalls.E n} {f g : OptimalBalls.E n → H}
    (hw : WeakPartialH v f g)
    (hc : ∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0) (ξ : OptimalBalls.E n) :
    𝓕 g ξ = (((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ := by
  obtain ⟨R, hfR⟩ := hc
  have hgR_lt : ∀ᵐ x ∂volume, R < ‖x‖ → g x = 0 := ae_zero_of_weakPartialH hw hfR
  let R' : ℝ := max R 0 + 1
  have hRR' : R < R' := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have hfR' : ∀ᵐ x ∂volume, R' ≤ ‖x‖ → f x = 0 := by
    filter_upwards [hfR] with x hx hle
    exact hx (hRR'.le.trans hle)
  have hgR' : ∀ᵐ x ∂volume, R' ≤ ‖x‖ → g x = 0 := by
    filter_upwards [hgR_lt] with x hx hle
    exact hx (hRR'.trans_le hle)
  let L : OptimalBalls.E n →L[ℝ] ℂ :=
    (((-2 * Real.pi : ℝ) : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))
  let e : OptimalBalls.E n → ℂ := fun x => Complex.exp (L x)
  have hL_apply (x : OptimalBalls.E n) :
      L x = ↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I := by
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm ξ x, smul_eq_mul]
    push_cast
    ring
  have he_smooth : ContDiff ℝ ∞ e := L.contDiff.cexp
  have he_fderiv (x : OptimalBalls.E n) :
      fderiv ℝ e x v = (((-2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I) * e x := by
    have hdf : fderiv ℝ e x = e x • L := (L.hasFDerivAt (x := x)).cexp.fderiv
    rw [hdf, smul_apply, smul_eq_mul, hL_apply v, real_inner_comm v ξ]
    push_cast
    ring
  let χ : ContDiffBump (0 : OptimalBalls.E n) :=
    ⟨R' + 1, R' + 2, by positivity, by linarith⟩
  let Ψ : OptimalBalls.E n → ℂ := fun x => (χ x : ℂ) * e x
  have hΨ_smooth : ContDiff ℝ ∞ Ψ :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul he_smooth
  have hΨ_supp : HasCompactSupport Ψ :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have htest := weakPartialH_complex_test hw hΨ_smooth hΨ_supp
  have hΨ_loc {x : OptimalBalls.E n} (hx : ‖x‖ < R') : Ψ =ᶠ[𝓝 x] e := by
    have hx_ball : x ∈ Metric.ball (0 : OptimalBalls.E n) χ.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖x‖ < R' + 1
      linarith
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hx_ball] with y hy
    simp [Ψ, hy]
  have hL_eq : (∫ x, Ψ x • g x) = 𝓕 g ξ := by
    rw [Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [hgR'] with x hxg
    by_cases hx : R' ≤ ‖x‖
    · simp [hxg hx]
    · rw [not_le] at hx
      rw [(hΨ_loc hx).eq_of_nhds]
      simp only [e, hL_apply]
  have hR_eq : -(∫ x, (fderiv ℝ Ψ x v) • f x) =
      (((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ := by
    have hcongr : (∫ x, (fderiv ℝ Ψ x v) • f x) =
        ∫ x, ((((-2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I) * e x) • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hfR'] with x hxf
      by_cases hx : R' ≤ ‖x‖
      · simp [hxf hx]
      · rw [not_le] at hx
        rw [(hΨ_loc hx).fderiv_eq, he_fderiv x]
    rw [hcongr]
    simp_rw [mul_smul (((-2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I)]
    rw [integral_smul, ← neg_smul]
    have hfe : (∫ x, e x • f x) = 𝓕 f ξ := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [e, hL_apply]
    rw [hfe]
    congr 1
    push_cast
    ring
  exact hL_eq.symm.trans (htest.trans hR_eq)

/-- Full Hilbert-valued Fourier characterization of `H¹(ℝ^n; H)` functions with almost everywhere
bounded support: `L²` membership of `𝓕 f`, coordinate Fourier multiplier formula for `𝓕 (g a)`,
and the Plancherel gradient energy identity. -/
theorem hilbert_spectrum_full {f : OptimalBalls.E n → H} {g : Fin n → OptimalBalls.E n → H}
    (h : H1H f g) (h1 : Integrable f volume)
    (hc : ∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0) :
    MemLp (𝓕 f) 2 volume ∧
    (∀ a ξ, 𝓕 (g a) ξ = (((2 * Real.pi * ξ a : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ) ∧
    Integrable (fun ξ : OptimalBalls.E n => (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) volume ∧
    (∫ ξ : OptimalBalls.E n, (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) =
      ∑ a, ∫ x, ‖g a x‖^2 := by
  have hf_plan := plancherel h1 h.1
  have hfg (a : Fin n) (ξ : OptimalBalls.E n) :
      𝓕 (g a) ξ = (((2 * Real.pi * ξ a : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ := by
    have hin : ⟪ξ, EuclideanSpace.single a (1 : ℝ)⟫_ℝ = ξ a :=
      (EuclideanSpace.inner_single_right a (1 : ℝ) ξ).trans (by simp)
    simpa only [hin] using fourier_of_weakPartialH (h.2 a).2 hc ξ
  have hnorm_a (a : Fin n) (ξ : OptimalBalls.E n) :
      ‖𝓕 (g a) ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * (ξ a) ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
    rw [hfg a ξ, norm_smul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsum_ξ (ξ : OptimalBalls.E n) :
      (2 * Real.pi * ‖ξ‖) ^ 2 * ‖𝓕 f ξ‖ ^ 2 = ∑ a : Fin n, ‖𝓕 (g a) ξ‖ ^ 2 := by
    simp_rw [hnorm_a]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    ring
  have hga_int (a : Fin n) : Integrable (g a) volume :=
    integrable_of_weakPartialH (h.2 a).2 hc
  have hga_plan (a : Fin n) :
      MemLp (𝓕 (g a)) 2 volume ∧ (∫ ξ, ‖𝓕 (g a) ξ‖ ^ 2) = ∫ x, ‖g a x‖ ^ 2 :=
    plancherel (hga_int a) (h.2 a).1
  have hint_sq (a : Fin n) : Integrable (fun ξ : OptimalBalls.E n => ‖𝓕 (g a) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hga_plan a).1.aestronglyMeasurable).1 (hga_plan a).1
  refine ⟨hf_plan.1, hfg, ?_, ?_⟩
  · simp_rw [hsum_ξ]
    exact integrable_finsetSum Finset.univ fun a _ => hint_sq a
  · simp_rw [hsum_ξ]
    rw [integral_finsetSum Finset.univ fun a _ => hint_sq a]
    exact Finset.sum_congr rfl fun a _ => (hga_plan a).2

/-- Hilbert-valued Fourier gradient energy identity on `ℝ^n`. -/
theorem hilbert_spectrum {f : OptimalBalls.E n → H} {g : Fin n → OptimalBalls.E n → H}
    (h : H1H f g) (h1 : Integrable f volume)
    (hc : ∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0) :
    Integrable (fun ξ : OptimalBalls.E n => (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) volume ∧
    (∫ ξ : OptimalBalls.E n, (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) =
      ∑ a, ∫ x, ‖g a x‖^2 :=
  (hilbert_spectrum_full h h1 hc).2.2

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Product of norms of two `L²` functions is integrable. -/
private lemma integrable_norm_mul_of_memLp_two
    {u : OptimalBalls.E n → ℂ} {w : OptimalBalls.E n → H}
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    Integrable (fun x => ‖u x‖ * ‖w x‖) volume := by
  have hsum : Integrable (fun x => ‖u x‖ ^ 2 + ‖w x‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu).add
      ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw)
  refine hsum.mono' (hu.aestronglyMeasurable.norm.mul hw.aestronglyMeasurable.norm) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖u x‖ - ‖w x‖)]

omit [CompleteSpace H] in
/-- When `f` and `g` lie in `L²`, a weak directional derivative `WeakPartialH v f g` holds
against every complex Schwartz test function (without requiring compact support). -/
theorem weakPartialH_schwartz_test {v : OptimalBalls.E n} {f g : OptimalBalls.E n → H}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hw : WeakPartialH v f g)
    (S : SchwartzMap (OptimalBalls.E n) ℂ) :
    (∫ x, S x • g x) = -(∫ x, (fderiv ℝ S x v) • f x) := by
  let χ₀ : ContDiffBump (0 : OptimalBalls.E n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχ₀ : ContDiff ℝ ∞ χ₀ := χ₀.contDiff
  have hdχ₀_cont : Continuous (fun y : OptimalBalls.E n => fderiv ℝ χ₀ y v) :=
    (hχ₀.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχ₀_supp : HasCompactSupport (fun y : OptimalBalls.E n => fderiv ℝ χ₀ y v) :=
    χ₀.hasCompactSupport.fderiv_apply ℝ v
  obtain ⟨M, hM⟩ :=
    hdχ₀_cont.norm.bddAbove_range_of_hasCompactSupport (hdχ₀_supp.comp_left norm_zero)
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hM'_bnd (y : OptimalBalls.E n) : ‖fderiv ℝ χ₀ y v‖ ≤ M' :=
    (hM (Set.mem_range_self y)).trans (le_max_left M 0)
  let r : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hr_pos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr_le_one (k : ℕ) : r k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let A : ℕ → OptimalBalls.E n →L[ℝ] OptimalBalls.E n :=
    fun k => r k • ContinuousLinearMap.id ℝ (OptimalBalls.E n)
  let c : ℕ → OptimalBalls.E n → ℝ := fun k x => χ₀ (A k x)
  let Ψ : ℕ → OptimalBalls.E n → ℂ := fun k x => (c k x : ℂ) * S x
  have hc_smooth (k : ℕ) : ContDiff ℝ ∞ (c k) := χ₀.contDiff.comp (A k).contDiff
  have hc_supp (k : ℕ) : HasCompactSupport (c k) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : OptimalBalls.E n) (2 * ((k : ℝ) + 1))) fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    apply hx
    apply χ₀.zero_of_le_dist
    rw [dist_zero_right]
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (hr_pos k).le]
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [r]
    rw [inv_mul_eq_div, le_div_iff₀ hkpos]
    exact hnot.le
  have hΨ_smooth (k : ℕ) : ContDiff ℝ ∞ (Ψ k) :=
    (Complex.ofRealCLM.contDiff.comp (hc_smooth k)).mul S.smooth'
  have hΨ_supp (k : ℕ) : HasCompactSupport (Ψ k) :=
    ((hc_supp k).comp_left Complex.ofReal_zero).mul_right
  have hstep (k : ℕ) : (∫ x, Ψ k x • g x) = -(∫ x, (fderiv ℝ (Ψ k) x v) • f x) :=
    weakPartialH_complex_test hw (hΨ_smooth k) (hΨ_supp k)
  have hc_tend (x : OptimalBalls.E n) : Tendsto (fun k => c k x) atTop (𝓝 1) := by
    have hA_tend : Tendsto (fun k => A k x) atTop (𝓝 0) := by
      simpa only [A, smul_apply, ContinuousLinearMap.id_apply, zero_smul] using hr_tend.smul_const x
    have h0 : χ₀ (0 : OptimalBalls.E n) = 1 :=
      χ₀.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simpa only [Function.comp_def, c, h0] using (χ₀.continuous.tendsto 0).comp hA_tend
  have hS_mem : MemLp (S : OptimalBalls.E n → ℂ) 2 volume := S.memLp 2 volume
  have hL_tend : Tendsto (fun k => ∫ x, Ψ k x • g x) atTop (𝓝 (∫ x, S x • g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖S x‖ * ‖g x‖)
      (fun k => (hΨ_smooth k).continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (integrable_norm_mul_of_memLp_two hS_mem hg)
      (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg χ₀.nonneg, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) χ₀.le_one
    · have h1 : Tendsto (fun k => Ψ k x) atTop (𝓝 (S x)) := by
        simpa only [Function.comp_def, Ψ, Complex.ofReal_one, one_mul] using
          ((Complex.continuous_ofReal.tendsto 1).comp (hc_tend x)).mul tendsto_const_nhds
      exact h1.smul_const (g x)
  let S' : SchwartzMap (OptimalBalls.E n) ℂ := LineDeriv.lineDerivOp v S
  have hS'_mem : MemLp (S' : OptimalBalls.E n → ℂ) 2 volume := S'.memLp 2 volume
  have hdΨ_eq (k : ℕ) (x : OptimalBalls.E n) :
      fderiv ℝ (Ψ k) x v =
        ((r k * fderiv ℝ χ₀ (A k x) v : ℝ) : ℂ) * S x + (c k x : ℂ) * S' x := by
    have hdc : HasFDerivAt (c k) ((fderiv ℝ χ₀ (A k x)).comp (A k)) x :=
      (hχ₀.differentiable (by simp) (A k x)).hasFDerivAt.comp x (A k).hasFDerivAt
    have hd1 : HasFDerivAt (fun z => (c k z : ℂ))
        (Complex.ofRealCLM.comp ((fderiv ℝ χ₀ (A k x)).comp (A k))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hdc
    have hd2 : HasFDerivAt (S : OptimalBalls.E n → ℂ) (fderiv ℝ (S : OptimalBalls.E n → ℂ) x) x :=
      S.differentiableAt.hasFDerivAt
    have happ := congrArg (fun L : OptimalBalls.E n →L[ℝ] ℂ => L v) (hd1.mul hd2).fderiv
    change fderiv ℝ (Ψ k) x v = _ at happ
    rw [happ]
    simp only [A, c, S', SchwartzMap.lineDerivOp_apply_eq_fderiv, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      Complex.ofRealCLM_apply, ContinuousLinearMap.map_smul_of_tower, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  have hR_tend :
      Tendsto (fun k => ∫ x, (fderiv ℝ (Ψ k) x v) • f x) atTop
        (𝓝 (∫ x, (fderiv ℝ S x v) • f x)) := by
    have hdom_int : Integrable (fun x => M' * (‖S x‖ * ‖f x‖) + ‖S' x‖ * ‖f x‖) volume :=
      ((integrable_norm_mul_of_memLp_two hS_mem hf).const_mul M').add
        (integrable_norm_mul_of_memLp_two hS'_mem hf)
    refine tendsto_integral_of_dominated_convergence
      (fun x => M' * (‖S x‖ * ‖f x‖) + ‖S' x‖ * ‖f x‖)
      (fun k => (((hΨ_smooth k).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.smul hf.aestronglyMeasurable)
      hdom_int
      (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [hdΨ_eq k x, norm_smul]
      have htri : ‖((r k * fderiv ℝ χ₀ (A k x) v : ℝ) : ℂ) * S x + (c k x : ℂ) * S' x‖ ≤
          M' * ‖S x‖ + ‖S' x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (hr_pos k), ← Real.norm_eq_abs]
          have hprod : r k * ‖fderiv ℝ χ₀ (A k x) v‖ ≤ M' := by
            calc
              r k * ‖fderiv ℝ χ₀ (A k x) v‖ ≤ 1 * M' :=
                mul_le_mul (hr_le_one k) (hM'_bnd (A k x)) (norm_nonneg _) zero_le_one
              _ = M' := one_mul M'
          exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg χ₀.nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) χ₀.le_one
      calc
        ‖(((r k * fderiv ℝ χ₀ (A k x) v : ℝ) : ℂ) * S x + (c k x : ℂ) * S' x)‖ * ‖f x‖
          ≤ (M' * ‖S x‖ + ‖S' x‖) * ‖f x‖ :=
            mul_le_mul_of_nonneg_right htri (norm_nonneg _)
        _ = M' * (‖S x‖ * ‖f x‖) + ‖S' x‖ * ‖f x‖ := by ring
    · have hA_tend : Tendsto (fun k => A k x) atTop (𝓝 0) := by
        simpa only [A, smul_apply, ContinuousLinearMap.id_apply, zero_smul] using
          hr_tend.smul_const x
      have hd_tend : Tendsto (fun k => r k * fderiv ℝ χ₀ (A k x) v) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          hr_tend.mul ((hdχ₀_cont.tendsto 0).comp hA_tend)
      have hcoef_tend : Tendsto (fun k => fderiv ℝ (Ψ k) x v) atTop (𝓝 (fderiv ℝ S x v)) := by
        simp_rw [hdΨ_eq _ x]
        have h1 : Tendsto (fun k => ((r k * fderiv ℝ χ₀ (A k x) v : ℝ) : ℂ) * S x) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
            ((Complex.continuous_ofReal.tendsto 0).comp hd_tend).mul tendsto_const_nhds
        have h2 : Tendsto (fun k => (c k x : ℂ) * S' x) atTop (𝓝 (fderiv ℝ S x v)) := by
          simpa only [Function.comp_def, S', SchwartzMap.lineDerivOp_apply_eq_fderiv,
            Complex.ofReal_one, one_mul]
            using ((Complex.continuous_ofReal.tendsto 1).comp (hc_tend x)).mul tendsto_const_nhds
        simpa only [zero_add] using h1.add h2
      exact hcoef_tend.smul_const (f x)
  exact tendsto_nhds_unique hL_tend (hR_tend.neg.congr fun k => (hstep k).symm)

set_option maxHeartbeats 1000000 in
/-- General `L²` Fourier characterization of a Hilbert-valued weak directional derivative
(without compact support or `L¹` hypotheses): the `L²` Fourier transform of `g` equals
`(2π ⟪ξ, v⟫ i) • 𝓕 (hf.toLp f)` almost everywhere. -/
theorem fourier_toLp_of_weakPartialH {v : OptimalBalls.E n} {f g : OptimalBalls.E n → H}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hw : WeakPartialH v f g) :
    ((𝓕 (hg.toLp g) : Lp H 2 (volume : Measure (OptimalBalls.E n))) : OptimalBalls.E n → H)
      =ᵐ[volume]
    fun ξ : OptimalBalls.E n =>
      (((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        (𝓕 (hf.toLp f) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ := by
  let F : Lp H 2 (volume : Measure (OptimalBalls.E n)) := hf.toLp f
  let G : Lp H 2 (volume : Measure (OptimalBalls.E n)) := hg.toLp g
  have hdist : (G : TemperedDistribution (OptimalBalls.E n) H) =
      LineDeriv.lineDerivOp v (F : TemperedDistribution (OptimalBalls.E n) H) := by
    ext S
    rw [TemperedDistribution.lineDerivOp_apply_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    have hL : (∫ x, S x • G x) = ∫ x, S x • g x := by
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    have hR : (∫ x, (-LineDeriv.lineDerivOp v S) x • F x) =
        -(∫ x, (fderiv ℝ S x v) • f x) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      dsimp only [F]
      rw [hx]
      simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact hL.trans ((weakPartialH_schwartz_test hf hg hw S).trans hR.symm)
  have hFdist := congrArg (𝓕 : TemperedDistribution (OptimalBalls.E n) H →
      TemperedDistribution (OptimalBalls.E n) H) hdist
  rw [Lp.fourier_toTemperedDistribution_eq G,
    TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq F] at hFdist
  have hmul_cont : Continuous (fun ξ : OptimalBalls.E n =>
      (((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 G)).locallyIntegrable one_le_two)
    (((Lp.memLp (𝓕 F)).locallyIntegrable one_le_two).continuous_smul hmul_cont) ?_
  intro φ hφ hcφ
  have hΦ1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hcφ.comp_left rfl
  have hΦ2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
  let Φ : SchwartzMap (OptimalBalls.E n) ℂ := hΦ1.toSchwartzMap hΦ2
  have hΦ_apply (ξ : OptimalBalls.E n) : Φ ξ = (φ ξ : ℂ) := rfl
  have k := DFunLike.congr_fun hFdist Φ
  rw [Lp.toTemperedDistribution_apply, smul_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply] at k
  have hL : (∫ ξ, φ ξ • (𝓕 G : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ) =
      ∫ ξ, Φ ξ • (𝓕 G : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ := by
    simp only [hΦ_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  have htemp : (fun ξ : OptimalBalls.E n => (⟪ξ, v⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
  have hR : (2 * (Real.pi : ℂ) * Complex.I) •
      (∫ ξ, (SchwartzMap.smulLeftCLM ℂ (fun ξ : OptimalBalls.E n => (⟪ξ, v⟫_ℝ : ℂ)) Φ) ξ •
        (𝓕 F : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ) =
      ∫ ξ, φ ξ • ((((2 * Real.pi * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        (𝓕 F : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ) := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [F]
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp, hΦ_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, smul_smul]
    congr 1
    push_cast
    ring
  exact hL.trans (k.trans hR)

/-- General `L²` Fourier gradient energy identity for `H¹(ℝ^n; H)` without compact support
or `L¹` hypotheses. -/
theorem hilbert_spectrum_L2 {f : OptimalBalls.E n → H} {g : Fin n → OptimalBalls.E n → H}
    (h : H1H f g) :
    Integrable (fun ξ : OptimalBalls.E n =>
      (2 * Real.pi * ‖ξ‖)^2 *
        ‖(𝓕 (h.1.toLp f) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖^2) volume ∧
    (∫ ξ : OptimalBalls.E n,
      (2 * Real.pi * ‖ξ‖)^2 *
        ‖(𝓕 (h.1.toLp f) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖^2) =
      ∑ a, ∫ x, ‖g a x‖^2 := by
  let F : Lp H 2 (volume : Measure (OptimalBalls.E n)) := h.1.toLp f
  let G : Fin n → Lp H 2 (volume : Measure (OptimalBalls.E n)) := fun a => (h.2 a).1.toLp (g a)
  have hfg (a : Fin n) :
      ((𝓕 (G a) : Lp H 2 (volume : Measure (OptimalBalls.E n))) : OptimalBalls.E n → H)
        =ᵐ[volume]
      fun ξ : OptimalBalls.E n =>
        (((2 * Real.pi * ξ a : ℝ) : ℂ) * Complex.I) •
          (𝓕 F : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ := by
    filter_upwards [fourier_toLp_of_weakPartialH h.1 (h.2 a).1 (h.2 a).2] with ξ hξ
    have hin : ⟪ξ, EuclideanSpace.single a (1 : ℝ)⟫_ℝ = ξ a :=
      (EuclideanSpace.inner_single_right a (1 : ℝ) ξ).trans (by simp)
    simpa only [hin] using hξ
  have hnorm_ae (a : Fin n) :
      (fun ξ : OptimalBalls.E n =>
        ‖(𝓕 (G a) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖ ^ 2)
        =ᵐ[volume]
      fun ξ : OptimalBalls.E n =>
        (2 * Real.pi) ^ 2 * (ξ a) ^ 2 *
          ‖(𝓕 F : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖ ^ 2 := by
    filter_upwards [hfg a] with ξ hξ
    rw [hξ, norm_smul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsum_ae :
      (fun ξ : OptimalBalls.E n =>
        ∑ a : Fin n, ‖(𝓕 (G a) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖ ^ 2)
        =ᵐ[volume]
      fun ξ : OptimalBalls.E n =>
        (2 * Real.pi * ‖ξ‖) ^ 2 *
          ‖(𝓕 F : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖ ^ 2 := by
    have hall : ∀ᵐ ξ ∂volume, ∀ a : Fin n,
        ‖(𝓕 (G a) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖ ^ 2 =
          (2 * Real.pi) ^ 2 * (ξ a) ^ 2 *
            ‖(𝓕 F : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖ ^ 2 :=
      ae_all_iff.mpr hnorm_ae
    filter_upwards [hall] with ξ hξ
    simp_rw [hξ]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    ring
  have hint_a (a : Fin n) :
      Integrable (fun ξ : OptimalBalls.E n =>
        ‖(𝓕 (G a) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖ ^ 2) volume := by
    have hm := Lp.memLp (𝓕 (G a))
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hint_sum :
      Integrable (fun ξ : OptimalBalls.E n =>
        ∑ a : Fin n, ‖(𝓕 (G a) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun a _ => hint_a a
  have hG_int_eq (a : Fin n) :
      (∫ ξ : OptimalBalls.E n,
        ‖(𝓕 (G a) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖ ^ 2) =
        ∫ x, ‖g a x‖ ^ 2 := by
    let FG : Lp H 2 (volume : Measure (OptimalBalls.E n)) := 𝓕 (G a)
    have hm : MemLp FG 2 volume := Lp.memLp FG
    have htoLp : hm.toLp FG = FG := Lp.ext hm.coeFn_toLp
    change (∫ ξ : OptimalBalls.E n, ‖FG ξ‖ ^ 2) = ∫ x, ‖g a x‖ ^ 2
    rw [← norm_toLp_sq hm, htoLp, Lp.norm_fourier_eq, norm_toLp_sq (h.2 a).1]
  refine ⟨hint_sum.congr hsum_ae, ?_⟩
  rw [← integral_congr_ae hsum_ae, integral_finsetSum Finset.univ fun a _ => hint_a a]
  exact Finset.sum_congr rfl fun a _ => hG_int_eq a

/-- Hilbert-valued Fourier gradient energy identity for `f ∈ H¹(ℝ^n; H) ∩ L¹(ℝ^n; H)`
without requiring compact support. -/
theorem hilbert_spectrum_of_integrable {f : OptimalBalls.E n → H}
    {g : Fin n → OptimalBalls.E n → H}
    (h : H1H f g) (h1 : Integrable f volume) :
    Integrable (fun ξ : OptimalBalls.E n => (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) volume ∧
    (∫ ξ : OptimalBalls.E n, (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) =
      ∑ a, ∫ x, ‖g a x‖^2 := by
  obtain ⟨hint, heq⟩ := hilbert_spectrum_L2 h
  have hae :
      (fun ξ : OptimalBalls.E n =>
        (2 * Real.pi * ‖ξ‖)^2 *
          ‖(𝓕 (h.1.toLp f) : Lp H 2 (volume : Measure (OptimalBalls.E n))) ξ‖^2)
        =ᵐ[volume]
      fun ξ : OptimalBalls.E n => (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2 := by
    filter_upwards [RoundDrop.Plancherel.forward_ae h1 h.1] with ξ hξ
    rw [hξ]
  exact ⟨hint.congr hae, (integral_congr_ae hae).symm.trans heq⟩

end Hilbert

/-! ## Spinor `H¹(whole d)` specialization -/

/-- Coordinate weak partial derivatives of a spinor field in `H¹(whole d)` with almost everywhere
bounded support are globally integrable. -/
theorem integrable_grad {d : Dim} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (h : H1 (whole d) f g) (hc : ∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0)
    (a : Fin d.toNat) :
    Integrable (g a) volume :=
  integrable_of_weakPartialH (h.2 a).2 hc

/-- Pointwise Fourier multiplier formula for the weak gradient of a spinor field in `H¹(whole d)`
with almost everywhere bounded support. -/
theorem fourier_grad {d : Dim} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (h : H1 (whole d) f g) (h1 : Integrable f volume)
    (hc : ∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0)
    (a : Fin d.toNat) (ξ : Space d) :
    𝓕 (g a) ξ = (((2 * Real.pi * ξ a : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ :=
  (hilbert_spectrum_full h h1 hc).2.1 a ξ

/-- Almost-everywhere `L²` Fourier multiplier formula for the weak gradient of a spinor field
in `H¹(whole d)` (without compact support or `L¹` hypotheses). -/
theorem fourier_toLp_grad {d : Dim} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (h : H1 (whole d) f g) (a : Fin d.toNat) :
    let hf2 : MemLp f 2 volume := h.1
    let hga2 : MemLp (g a) 2 volume := (h.2 a).1
    ((𝓕 (hga2.toLp (g a)) : Lp Spinor 2 (volume : Measure (Space d))) : Space d → Spinor)
      =ᵐ[volume]
    fun ξ : Space d =>
      (((2 * Real.pi * ξ a : ℝ) : ℂ) * Complex.I) •
        (𝓕 (hf2.toLp f) : Lp Spinor 2 (volume : Measure (Space d))) ξ := by
  intro hf2 hga2
  filter_upwards [fourier_toLp_of_weakPartialH hf2 hga2 (h.2 a).2] with ξ hξ
  have hin : ⟪ξ, axis (d := d) a⟫_ℝ = ξ a :=
    (EuclideanSpace.inner_single_right a (1 : ℝ) ξ).trans (by simp)
  simpa only [hin] using hξ

/-- Almost-everywhere Fourier multiplier formula for the `L²` Fourier transform of the weak
gradient of a spinor field in `H¹(whole d) ∩ L¹` (without compact support). -/
theorem fourier_toLp_grad_of_integrable {d : Dim} {f : Space d → Spinor}
    {g : Fin d.toNat → Space d → Spinor}
    (h : H1 (whole d) f g) (h1 : Integrable f volume) (a : Fin d.toNat) :
    let hga2 : MemLp (g a) 2 volume := (h.2 a).1
    ((𝓕 (hga2.toLp (g a)) : Lp Spinor 2 (volume : Measure (Space d))) : Space d → Spinor)
      =ᵐ[volume]
    fun ξ : Space d => (((2 * Real.pi * ξ a : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ := by
  intro hga2
  have hf2 : MemLp f 2 volume := h.1
  filter_upwards [fourier_toLp_grad h a, RoundDrop.Plancherel.forward_ae h1 hf2] with ξ hξ1 hξ2
  rw [hξ1, hξ2]

/-- General `L²` Fourier characterization of the gradient energy for `H¹(whole d)` spinor fields
(without compact support or `L¹` hypotheses). -/
theorem spectrum_L2 {d : Dim} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (h : H1 (whole d) f g) :
    let hf2 : MemLp f 2 volume := h.1
    Integrable (fun ξ : Space d =>
      (2 * Real.pi * ‖ξ‖)^2 *
        ‖(𝓕 (hf2.toLp f) : Lp Spinor 2 (volume : Measure (Space d))) ξ‖^2) volume ∧
    (∫ ξ : Space d,
      (2 * Real.pi * ‖ξ‖)^2 *
        ‖(𝓕 (hf2.toLp f) : Lp Spinor 2 (volume : Measure (Space d))) ξ‖^2) =
      ∑ a, ∫ x, ‖g a x‖^2 :=
  hilbert_spectrum_L2 h

/-- Fourier characterization of the gradient energy for `H¹(whole d) ∩ L¹` spinor fields
without requiring compact support. -/
theorem spectrum_of_integrable {d : Dim} {f : Space d → Spinor}
    {g : Fin d.toNat → Space d → Spinor}
    (h : H1 (whole d) f g) (h1 : Integrable f volume) :
    Integrable (fun ξ : Space d => (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) volume ∧
    (∫ ξ : Space d, (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) =
      ∑ a, ∫ x, ‖g a x‖^2 :=
  hilbert_spectrum_of_integrable h h1

/-- Fourier characterization of the gradient energy for `H¹(whole d)` spinor fields with almost
everywhere bounded support. -/
theorem spectrum {d : Dim} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (h : H1 (whole d) f g) (h1 : Integrable f volume)
    (hc : ∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0) :
    Integrable (fun ξ : Space d => (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) volume ∧
    (∫ ξ : Space d, (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 f ξ‖^2) =
      ∑ a, ∫ x, ‖g a x‖^2 :=
  hilbert_spectrum h h1 hc

end RoundDrop.WeakFourier
