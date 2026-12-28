-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpinFramePatch

@[expose] public section
noncomputable section
namespace RoundDrop.SpinFrame

open HubbardCoexistence HubbardFerro HubbardRegion HubbardRegion.Pieces
open MeasureTheory Filter Topology Set NNReal
open scoped ENNReal InnerProductSpace ContDiff BigOperators

/-!
# Open-patch derivative bounds and partition-of-unity kinetic estimate (Lemma 3.1)

This module develops:
1. Smoothness of `normalizeSpinor` away from zero, Fréchet derivative bounds
   `‖fderiv ℝ χ x v‖ ≤ (1 / √3) * ‖fderiv ℝ n x v‖` and `gradSq χ x ≤ (1 / 3) * gradSq n x`
   on open patches, and vanishing of the real Berry connection
   `(⟪χ x, fderiv ℝ χ x v⟫_ℂ).re = 0`.
2. Proof from scratch that `HubbardRegion.alpha d ≤ 1`, hence the anisotropic Pauli kinetic
   energy density is bounded pointwise by `gradSq`.
3. Locally finite partition-of-unity spin-frame construction `partitionSpinor D n θ k`
   (extended by `0` outside `D`), fibrewise Pauli-projector partition, and the exact
   gradient-squared decoupling identity and kinetic energy bound for `ψ * θ_k • χ_k`:
   `∑' k, gradSq (ψ * θ_k • χ_k) x = gradSq ψ x + ψ x ^ 2 * ∑' k, gradSq (θ_k) x`
   `+ ψ x ^ 2 * ∑' k, θ_k x ^ 2 * gradSq χ_k x`
   `≤ gradSq ψ x + (1 / 3) * ψ x ^ 2 * gradSq n x + ψ x ^ 2 * ∑' k, gradSq (θ_k) x`.

No analytic operator assumptions appear in this module.
-/

section OpenPatchDerivatives

/-- Sum of squared norms of coordinate directional Fréchet derivatives `∑_a ‖∂_a f(x)‖²`. -/
def gradSq {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space d → E) (x : Space d) : ℝ :=
  ∑ a : Fin d.toNat, ‖fderiv ℝ f x (HubbardRegion.axis (d := d) a)‖ ^ 2

lemma gradSq_nonneg {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space d → E) (x : Space d) : 0 ≤ gradSq f x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

@[simp]
lemma gradSq_zero {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Space d) : gradSq (0 : Space d → E) x = 0 := by
  have hfd : fderiv ℝ (0 : Space d → E) x = 0 := (hasFDerivAt_const (0 : E) x).fderiv
  simp [gradSq, hfd]

lemma gradSq_eq_of_eventuallyEq {d : Dim} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space d → E} {x : Space d} (h : f =ᶠ[𝓝 x] g) :
    gradSq f x = gradSq g x := by
  simp only [gradSq, h.fderiv_eq]

lemma eq_zero_and_gradSq_eq_zero_of_notMem_tsupport {d : Dim} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space d → E} {x : Space d}
    (hx : x ∉ tsupport f) : f x = 0 ∧ gradSq f x = 0 := by
  have hnhds : (tsupport f)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
  have hev : f =ᶠ[𝓝 x] (0 : Space d → E) := by
    filter_upwards [hnhds] with y hy
    by_contra hne
    exact hy (subset_closure hne)
  exact ⟨hev.eq_of_nhds, by rw [gradSq_eq_of_eventuallyEq hev, gradSq_zero]⟩

lemma contDiff_bloch {k : WithTop ℕ∞} : ContDiff ℝ k bloch := by
  have hc : ∀ i : Fin 2, ContDiff ℝ k (fun v : Spinor => v i) := fun _ => contDiff_piLp_apply 2
  have hx : ContDiff ℝ k (fun v : Spinor => star (v 0) * v 1) := by
    simp only [Complex.star_def]
    exact (Complex.conjCLE.contDiff.comp (hc 0)).mul (hc 1)
  refine (contDiff_piLp 2).mpr (fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp hx)
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp hx)
  · exact ((hc 0).norm_sq ℂ).sub ((hc 1).norm_sq ℂ)

lemma contDiff_pauliProject_left {k : WithTop ℕ∞} (χ₀ : Spinor) :
    ContDiff ℝ k (fun m : Direction => pauliProject m χ₀) := by
  have ha : ∀ i : Fin 3, ContDiff ℝ k (fun m : Direction => (m i : ℂ)) :=
    fun _ => Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)
  refine (contDiff_piLp 2).mpr (fun i => ?_)
  fin_cases i
  · simp only [Fin.zero_eta, pauliProject_zero]
    exact contDiff_const.mul (((contDiff_const.add (ha 2)).mul contDiff_const).add
      (((ha 0).sub (contDiff_const.mul (ha 1))).mul contDiff_const))
  · simp only [Fin.reduceFinMk, pauliProject_one]
    exact contDiff_const.mul ((((ha 0).add (contDiff_const.mul (ha 1))).mul contDiff_const).add
      ((contDiff_const.sub (ha 2)).mul contDiff_const))

lemma contDiff_pauliProject_right {k : WithTop ℕ∞} (n : Direction) :
    ContDiff ℝ k (fun z : Spinor => pauliProject n z) := by
  have hb : ∀ i : Fin 2, ContDiff ℝ k (fun z : Spinor => z i) := fun _ => contDiff_piLp_apply 2
  refine (contDiff_piLp 2).mpr (fun i => ?_)
  fin_cases i
  · simp only [Fin.zero_eta, pauliProject_zero]
    exact contDiff_const.mul ((contDiff_const.mul (hb 0)).add (contDiff_const.mul (hb 1)))
  · simp only [Fin.reduceFinMk, pauliProject_one]
    exact contDiff_const.mul ((contDiff_const.mul (hb 0)).add (contDiff_const.mul (hb 1)))

lemma contDiff_spinor_norm_sq {k : WithTop ℕ∞} : ContDiff ℝ k (fun v : Spinor => ‖v‖ ^ 2) := by
  have h : (fun v : Spinor => ‖v‖ ^ 2) = fun v : Spinor => ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    ext v
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [h]
  have hc0 : ContDiff ℝ k (fun v : Spinor => v 0) := contDiff_piLp_apply 2
  have hc1 : ContDiff ℝ k (fun v : Spinor => v 1) := contDiff_piLp_apply 2
  exact (hc0.norm_sq ℂ).add (hc1.norm_sq ℂ)

lemma contDiffAt_spinor_norm {k : WithTop ℕ∞} {w : Spinor} (hw : w ≠ 0) :
    ContDiffAt ℝ k (fun v : Spinor => ‖v‖) w := by
  have h : (fun v : Spinor => ‖v‖) = fun v : Spinor => Real.sqrt (‖v‖ ^ 2) := by
    ext v
    exact (Real.sqrt_sq (norm_nonneg v)).symm
  rw [h]
  exact contDiff_spinor_norm_sq.contDiffAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))

theorem contDiffAt_normalizeSpinor {k : WithTop ℕ∞} {w : Spinor} (hw : w ≠ 0) :
    ContDiffAt ℝ k normalizeSpinor w :=
  ((contDiffAt_spinor_norm hw).inv (norm_ne_zero_iff.mpr hw)).smul contDiffAt_id

lemma differentiableAt_pauliProject_comp {d : Dim} (χ₀ : Spinor) {n : Space d → Direction}
    {x : Space d} (hdn : DifferentiableAt ℝ n x) :
    DifferentiableAt ℝ (fun z => pauliProject (n z) χ₀) x := by
  have hf : DifferentiableAt ℝ (fun m : Direction => pauliProject m χ₀) (n x) :=
    ((contDiff_pauliProject_left (k := 1) χ₀).differentiable one_ne_zero).differentiableAt
  change DifferentiableAt ℝ ((fun m : Direction => pauliProject m χ₀) ∘ n) x
  exact DifferentiableAt.comp x hf hdn

theorem differentiableAt_spinFrameFrom {d : Dim} {χ₀ : Spinor} {n : Space d → Direction}
    {x : Space d} (hχ₀ : ‖χ₀‖ = 1) (hnx : ‖n x‖ = 1) (hoscx : ‖n x - bloch χ₀‖ ≤ 1)
    (hdn : DifferentiableAt ℝ n x) :
    DifferentiableAt ℝ (spinFrameFrom χ₀ n) x := by
  have hdP : DifferentiableAt ℝ (fun z => pauliProject (n z) χ₀) x :=
    differentiableAt_pauliProject_comp χ₀ hdn
  have hPx_ne : pauliProject (n x) χ₀ ≠ 0 := proj_ne_zero_of_osc_le_one hnx hχ₀ hoscx
  have hnorm_diff : DifferentiableAt ℝ normalizeSpinor (pauliProject (n x) χ₀) :=
    (contDiffAt_normalizeSpinor (k := 1) hPx_ne).differentiableAt one_ne_zero
  change DifferentiableAt ℝ (normalizeSpinor ∘ fun z => pauliProject (n z) χ₀) x
  exact DifferentiableAt.comp x hnorm_diff hdP

/-- Vanishing of the real part of the Berry connection `Re ⟪χ(x), ∂_v χ(x)⟫ = 0`. -/
theorem re_inner_fderiv_spinFrameFrom_eq_zero {d : Dim} {χ₀ : Spinor}
    {n : Space d → Direction} {x : Space d} (hχ₀ : ‖χ₀‖ = 1) (hnx : ‖n x‖ = 1)
    (hoscx : ‖n x - bloch χ₀‖ ≤ 1) (hdn : DifferentiableAt ℝ n x) (v : Space d) :
    (⟪spinFrameFrom χ₀ n x, fderiv ℝ (spinFrameFrom χ₀ n) x v⟫_ℂ).re = 0 := by
  let P : Space d → Spinor := fun z => pauliProject (n z) χ₀
  let g : Space d → Spinor := spinFrameFrom χ₀ n
  have hdP : DifferentiableAt ℝ P x := differentiableAt_pauliProject_comp χ₀ hdn
  have hPx_ne : P x ≠ 0 := proj_ne_zero_of_osc_le_one hnx hχ₀ hoscx
  have hdg : DifferentiableAt ℝ g x := differentiableAt_spinFrameFrom hχ₀ hnx hoscx hdn
  let slope_g : ℝ → Spinor := fun t => t⁻¹ • (g (x + t • v) - g x)
  have hlim_g : Tendsto slope_g (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) :=
    (hdg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hline : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  have hev_P : ∀ᶠ t : ℝ in 𝓝[>] 0, P (x + t • v) ≠ 0 :=
    hline.eventually (hdP.continuousAt.eventually_ne hPx_ne)
  have hgx_norm : ‖g x‖ = 1 := norm_normalizeSpinor hPx_ne
  have hev_eq :
      (fun t : ℝ => -2 * (⟪g x, slope_g t⟫_ℂ).re) =ᶠ[𝓝[>] 0] (fun t : ℝ => t * ‖slope_g t‖ ^ 2) := by
    filter_upwards [hev_P, self_mem_nhdsWithin] with t hPt (ht : 0 < t)
    have hgt_norm : ‖g (x + t • v)‖ = 1 := norm_normalizeSpinor hPt
    have hsub_sq : ‖g (x + t • v) - g x‖ ^ 2 = 2 - 2 * (⟪g x, g (x + t • v)⟫_ℂ).re := by
      rw [norm_sub_rev, spinor_norm_sub_sq, hgx_norm, hgt_norm]
      ring
    have hinner_slope :
        (⟪g x, slope_g t⟫_ℂ).re = t⁻¹ * ((⟪g x, g (x + t • v)⟫_ℂ).re - 1) := by
      dsimp only [slope_g]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, inner_sub_right,
        inner_self_eq_norm_sq_to_K, hgx_norm]
      simp
    have hnorm_slope : t * ‖slope_g t‖ ^ 2 = t⁻¹ * ‖g (x + t • v) - g x‖ ^ 2 := by
      dsimp only [slope_g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_pow]
      field_simp [ht.ne']
    rw [hinner_slope, hnorm_slope, hsub_sq]
    ring
  have hcont_lhs : Continuous (fun w : Spinor => -2 * (⟪g x, w⟫_ℂ).re) :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_const.inner continuous_id))
  have hlim_lhs :
      Tendsto (fun t : ℝ => -2 * (⟪g x, slope_g t⟫_ℂ).re) (𝓝[>] 0)
        (𝓝 (-2 * (⟪g x, fderiv ℝ g x v⟫_ℂ).re)) :=
    (hcont_lhs.tendsto (fderiv ℝ g x v)).comp hlim_g
  have hlim_rhs :
      Tendsto (fun t : ℝ => t * ‖slope_g t‖ ^ 2) (𝓝[>] 0)
        (𝓝 ((0 : ℝ) * ‖fderiv ℝ g x v‖ ^ 2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul ((hlim_g.norm).pow 2)
  have hzero : -2 * (⟪g x, fderiv ℝ g x v⟫_ℂ).re = (0 : ℝ) * ‖fderiv ℝ g x v‖ ^ 2 :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev_eq.symm)
  linarith

/-- Sharp directional derivative inequality `‖∂_v χ(x)‖² ≤ (1 / 3) ‖∂_v n(x)‖²`. -/
theorem norm_fderiv_spinFrameFrom_sq_le {d : Dim} {χ₀ : Spinor}
    {n : Space d → Direction} {x : Space d} (hχ₀ : ‖χ₀‖ = 1) (hnx : ‖n x‖ = 1)
    (hoscx : ‖n x - bloch χ₀‖ ≤ 1) (hdn : DifferentiableAt ℝ n x) (v : Space d) :
    ‖fderiv ℝ (spinFrameFrom χ₀ n) x v‖ ^ 2 ≤ (1 / 3 : ℝ) * ‖fderiv ℝ n x v‖ ^ 2 := by
  let P : Space d → Spinor := fun z => pauliProject (n z) χ₀
  let g : Space d → Spinor := spinFrameFrom χ₀ n
  have hdP : DifferentiableAt ℝ P x := differentiableAt_pauliProject_comp χ₀ hdn
  have hPx_ne : P x ≠ 0 := proj_ne_zero_of_osc_le_one hnx hχ₀ hoscx
  have hdg : DifferentiableAt ℝ g x := differentiableAt_spinFrameFrom hχ₀ hnx hoscx hdn
  let slope_g : ℝ → Spinor := fun t => t⁻¹ • (g (x + t • v) - g x)
  let slope_n : ℝ → Direction := fun t => t⁻¹ • (n (x + t • v) - n x)
  have hlim_g : Tendsto slope_g (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) :=
    (hdg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hlim_n : Tendsto slope_n (𝓝[>] 0) (𝓝 (fderiv ℝ n x v)) :=
    (hdn.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hline : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  have hev_P : ∀ᶠ t : ℝ in 𝓝[>] 0, P (x + t • v) ≠ 0 :=
    hline.eventually (hdP.continuousAt.eventually_ne hPx_ne)
  have hev_le :
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖P (x + t • v)‖ * ‖P x‖ * ‖slope_g t‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖slope_n t‖ ^ 2 := by
    filter_upwards [hev_P, self_mem_nhdsWithin] with t hPt (ht : 0 < t)
    have hmul := mul_norm_sub_sq_normalizeSpinor_le hPt hPx_ne
    have hdiff : ‖P (x + t • v) - P x‖ ^ 2 = (1 / 4 : ℝ) * ‖n (x + t • v) - n x‖ ^ 2 := by
      dsimp only [P]
      rw [pauliProject_sub_norm_sq, hχ₀, one_pow, mul_one]
    change ‖P (x + t • v)‖ * ‖P x‖ * ‖g (x + t • v) - g x‖ ^ 2 ≤ ‖P (x + t • v) - P x‖ ^ 2 at hmul
    rw [hdiff] at hmul
    have hsg : ‖slope_g t‖ ^ 2 = (t⁻¹) ^ 2 * ‖g (x + t • v) - g x‖ ^ 2 := by
      dsimp only [slope_g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_pow]
    have hsn : ‖slope_n t‖ ^ 2 = (t⁻¹) ^ 2 * ‖n (x + t • v) - n x‖ ^ 2 := by
      dsimp only [slope_n]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_pow]
    rw [hsg, hsn]
    have hscaled := mul_le_mul_of_nonneg_left hmul (sq_nonneg t⁻¹)
    linarith
  have hlim_P : Tendsto (fun t : ℝ => ‖P (x + t • v)‖) (𝓝[>] 0) (𝓝 ‖P x‖) :=
    (hdP.continuousAt.norm.tendsto).comp hline
  have hlim_lhs :
      Tendsto (fun t : ℝ => ‖P (x + t • v)‖ * ‖P x‖ * ‖slope_g t‖ ^ 2) (𝓝[>] 0)
        (𝓝 (‖P x‖ * ‖P x‖ * ‖fderiv ℝ g x v‖ ^ 2)) :=
    (hlim_P.mul tendsto_const_nhds).mul ((hlim_g.norm).pow 2)
  have hlim_rhs :
      Tendsto (fun t : ℝ => (1 / 4 : ℝ) * ‖slope_n t‖ ^ 2) (𝓝[>] 0)
        (𝓝 ((1 / 4 : ℝ) * ‖fderiv ℝ n x v‖ ^ 2)) :=
    tendsto_const_nhds.mul ((hlim_n.norm).pow 2)
  have hbound : ‖P x‖ * ‖P x‖ * ‖fderiv ℝ g x v‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖fderiv ℝ n x v‖ ^ 2 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev_le
  have hPx_sq : (3 / 4 : ℝ) ≤ ‖P x‖ ^ 2 := three_quarters_le_proj_norm_sq hnx hχ₀ hoscx
  have hlower :
      (3 / 4 : ℝ) * ‖fderiv ℝ g x v‖ ^ 2 ≤ ‖P x‖ * ‖P x‖ * ‖fderiv ℝ g x v‖ ^ 2 := by
    have hPx_mul : (3 / 4 : ℝ) ≤ ‖P x‖ * ‖P x‖ := by linarith
    exact mul_le_mul_of_nonneg_right hPx_mul (sq_nonneg _)
  linarith

theorem norm_fderiv_spinFrameFrom_le {d : Dim} {χ₀ : Spinor}
    {n : Space d → Direction} {x : Space d} (hχ₀ : ‖χ₀‖ = 1) (hnx : ‖n x‖ = 1)
    (hoscx : ‖n x - bloch χ₀‖ ≤ 1) (hdn : DifferentiableAt ℝ n x) (v : Space d) :
    ‖fderiv ℝ (spinFrameFrom χ₀ n) x v‖ ≤ frameLipConst * ‖fderiv ℝ n x v‖ := by
  have hsq :
      ‖fderiv ℝ (spinFrameFrom χ₀ n) x v‖ ^ 2 ≤ (frameLipConst * ‖fderiv ℝ n x v‖) ^ 2 := by
    rw [mul_pow, frameLipConst_sq]
    exact norm_fderiv_spinFrameFrom_sq_le hχ₀ hnx hoscx hdn v
  have hrhs : 0 ≤ frameLipConst * ‖fderiv ℝ n x v‖ :=
    mul_nonneg frameLipConst_nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (fderiv ℝ (spinFrameFrom χ₀ n) x v)]

theorem opNorm_fderiv_spinFrameFrom_le {d : Dim} {χ₀ : Spinor}
    {n : Space d → Direction} {x : Space d} (hχ₀ : ‖χ₀‖ = 1) (hnx : ‖n x‖ = 1)
    (hoscx : ‖n x - bloch χ₀‖ ≤ 1) (hdn : DifferentiableAt ℝ n x) :
    ‖fderiv ℝ (spinFrameFrom χ₀ n) x‖ ≤ frameLipConst * ‖fderiv ℝ n x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg frameLipConst_nonneg (norm_nonneg _)) (fun v => ?_)
  calc
    ‖fderiv ℝ (spinFrameFrom χ₀ n) x v‖
      ≤ frameLipConst * ‖fderiv ℝ n x v‖ :=
        norm_fderiv_spinFrameFrom_le hχ₀ hnx hoscx hdn v
    _ ≤ frameLipConst * (‖fderiv ℝ n x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) frameLipConst_nonneg
    _ = (frameLipConst * ‖fderiv ℝ n x‖) * ‖v‖ := by ring

/-- On an open patch `D`, `patchSpinor D n` is differentiable at `x ∈ D` if and only if
`n` is differentiable at `x` (since `bloch ∘ patchSpinor D n = n` on `D`). -/
theorem differentiableAt_patchSpinor_iff {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} (hD : IsOpen D) (hn : ∀ x ∈ D, ‖n x‖ = 1)
    (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1) {x : Space d} (hx : x ∈ D) :
    DifferentiableAt ℝ (patchSpinor D n) x ↔ DifferentiableAt ℝ n x := by
  constructor
  · intro hdχ
    have hbloch : DifferentiableAt ℝ bloch (patchSpinor D n x) :=
      ((contDiff_bloch (k := 1)).differentiable one_ne_zero).differentiableAt
    have hcomp : DifferentiableAt ℝ (bloch ∘ patchSpinor D n) x :=
      DifferentiableAt.comp x hbloch hdχ
    have hev : (bloch ∘ patchSpinor D n) =ᶠ[𝓝 x] n := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact patchSpinor_bloch hn hosc hy
    exact hcomp.congr_of_eventuallyEq hev.symm
  · intro hdn
    exact differentiableAt_spinFrameFrom (patchBaseSpinor_norm hn) (hn x hx)
      (patchBaseSpinor_osc_le_one hn hosc hx) hdn

/-- `C^k` regularity of `patchSpinor D n` on a patch `D` whenever `n` is `C^k` on `D`. -/
theorem contDiffOn_patchSpinor {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    {k : WithTop ℕ∞} (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    (hcn : ContDiffOn ℝ k n D) :
    ContDiffOn ℝ k (patchSpinor D n) D := by
  intro x hx
  let χ₀ := patchBaseSpinor D n
  have hP : ContDiffWithinAt ℝ k ((fun m : Direction => pauliProject m χ₀) ∘ n) D x :=
    (contDiff_pauliProject_left (k := k) χ₀).contDiffAt.comp_contDiffWithinAt x (hcn x hx)
  have hPx_ne : pauliProject (n x) χ₀ ≠ 0 :=
    proj_ne_zero_of_osc_le_one (hn x hx) (patchBaseSpinor_norm hn)
      (patchBaseSpinor_osc_le_one hn hosc hx)
  change ContDiffWithinAt ℝ k (normalizeSpinor ∘ ((fun m : Direction => pauliProject m χ₀) ∘ n)) D x
  exact (contDiffAt_normalizeSpinor (k := k) hPx_ne).comp_contDiffWithinAt x hP

/-- On an open patch `D`, `(⟪patchSpinor D n x, fderiv ℝ (patchSpinor D n) x v⟫_ℂ).re = 0`
holds for every `x ∈ D` (even without assuming differentiability at `x`). -/
theorem re_inner_fderiv_patchSpinor_eq_zero {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} (hD : IsOpen D) (hn : ∀ x ∈ D, ‖n x‖ = 1)
    (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1) {x : Space d} (hx : x ∈ D) (v : Space d) :
    (⟪patchSpinor D n x, fderiv ℝ (patchSpinor D n) x v⟫_ℂ).re = 0 := by
  by_cases hdn : DifferentiableAt ℝ n x
  · exact re_inner_fderiv_spinFrameFrom_eq_zero (patchBaseSpinor_norm hn) (hn x hx)
      (patchBaseSpinor_osc_le_one hn hosc hx) hdn v
  · have hdχ : ¬ DifferentiableAt ℝ (patchSpinor D n) x :=
      fun h => hdn ((differentiableAt_patchSpinor_iff hD hn hosc hx).mp h)
    rw [fderiv_zero_of_not_differentiableAt hdχ]
    simp

/-- Directional Fréchet derivative bound on an open patch `D`:
`‖fderiv ℝ (patchSpinor D n) x v‖² ≤ (1 / 3) ‖fderiv ℝ n x v‖²` for every `x ∈ D`. -/
theorem norm_fderiv_patchSpinor_sq_le {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} (hD : IsOpen D) (hn : ∀ x ∈ D, ‖n x‖ = 1)
    (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1) {x : Space d} (hx : x ∈ D) (v : Space d) :
    ‖fderiv ℝ (patchSpinor D n) x v‖ ^ 2 ≤ (1 / 3 : ℝ) * ‖fderiv ℝ n x v‖ ^ 2 := by
  by_cases hdn : DifferentiableAt ℝ n x
  · exact norm_fderiv_spinFrameFrom_sq_le (patchBaseSpinor_norm hn) (hn x hx)
      (patchBaseSpinor_osc_le_one hn hosc hx) hdn v
  · have hdχ : ¬ DifferentiableAt ℝ (patchSpinor D n) x :=
      fun h => hdn ((differentiableAt_patchSpinor_iff hD hn hosc hx).mp h)
    rw [fderiv_zero_of_not_differentiableAt hdχ, fderiv_zero_of_not_differentiableAt hdn]
    simp

theorem norm_fderiv_patchSpinor_le {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} (hD : IsOpen D) (hn : ∀ x ∈ D, ‖n x‖ = 1)
    (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1) {x : Space d} (hx : x ∈ D) (v : Space d) :
    ‖fderiv ℝ (patchSpinor D n) x v‖ ≤ frameLipConst * ‖fderiv ℝ n x v‖ := by
  by_cases hdn : DifferentiableAt ℝ n x
  · exact norm_fderiv_spinFrameFrom_le (patchBaseSpinor_norm hn) (hn x hx)
      (patchBaseSpinor_osc_le_one hn hosc hx) hdn v
  · have hdχ : ¬ DifferentiableAt ℝ (patchSpinor D n) x :=
      fun h => hdn ((differentiableAt_patchSpinor_iff hD hn hosc hx).mp h)
    rw [fderiv_zero_of_not_differentiableAt hdχ, fderiv_zero_of_not_differentiableAt hdn]
    simp

theorem opNorm_fderiv_patchSpinor_le {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} (hD : IsOpen D) (hn : ∀ x ∈ D, ‖n x‖ = 1)
    (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1) {x : Space d} (hx : x ∈ D) :
    ‖fderiv ℝ (patchSpinor D n) x‖ ≤ frameLipConst * ‖fderiv ℝ n x‖ := by
  by_cases hdn : DifferentiableAt ℝ n x
  · exact opNorm_fderiv_spinFrameFrom_le (patchBaseSpinor_norm hn) (hn x hx)
      (patchBaseSpinor_osc_le_one hn hosc hx) hdn
  · have hdχ : ¬ DifferentiableAt ℝ (patchSpinor D n) x :=
      fun h => hdn ((differentiableAt_patchSpinor_iff hD hn hosc hx).mp h)
    rw [fderiv_zero_of_not_differentiableAt hdχ, fderiv_zero_of_not_differentiableAt hdn]
    simp

/-- Sharp gradient-squared bound on an open patch `D`:
`|∇χ(x)|² ≤ (1 / 3) |∇n(x)|²` for every `x ∈ D`. -/
theorem gradSq_patchSpinor_le {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} (hD : IsOpen D) (hn : ∀ x ∈ D, ‖n x‖ = 1)
    (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1) {x : Space d} (hx : x ∈ D) :
    gradSq (patchSpinor D n) x ≤ (1 / 3 : ℝ) * gradSq n x := by
  unfold gradSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => norm_fderiv_patchSpinor_sq_le hD hn hosc hx _)

end OpenPatchDerivatives

section PauliKineticBound

lemma gamma_nonneg (d : Dim) : 0 ≤ HubbardRegion.gamma d := by
  cases d with
  | d2 =>
    unfold HubbardRegion.gamma
    have hp : 3 < Real.pi := Real.pi_gt_three
    have hlt : 2 / Real.pi ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  | d3 =>
    unfold HubbardRegion.gamma
    refine integral_nonneg (fun _ => div_nonneg ?_ ?_)
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
    · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- `HubbardRegion.alpha d ≤ 1` in both dimensions `d = 2` and `d = 3`, proved from scratch. -/
theorem alpha_le_one (d : Dim) : HubbardRegion.alpha d ≤ 1 := by
  unfold HubbardRegion.alpha
  have hg : 0 ≤ HubbardRegion.gamma d := gamma_nonneg d
  rw [div_le_one (by linarith)]
  linarith

/-- Single-component anisotropic Pauli kinetic quadratic form
`‖P_n v‖² + α_d ‖v - P_n v‖²` matching `HubbardRegion.orbitalEnergy`. -/
def pauliTerm (d : Dim) (n : Direction) (v : Spinor) : ℝ :=
  ‖pauliProject n v‖ ^ 2 + HubbardRegion.alpha d * ‖v - pauliProject n v‖ ^ 2

theorem pauliTerm_le_norm_sq (d : Dim) {n : Direction} (hn : ‖n‖ = 1) (v : Spinor) :
    pauliTerm d n v ≤ ‖v‖ ^ 2 := by
  unfold pauliTerm
  calc
    ‖pauliProject n v‖ ^ 2 + HubbardRegion.alpha d * ‖v - pauliProject n v‖ ^ 2
      ≤ ‖pauliProject n v‖ ^ 2 + 1 * ‖v - pauliProject n v‖ ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (alpha_le_one d) (sq_nonneg _))
    _ = ‖v‖ ^ 2 := by
        rw [one_mul]
        exact pauli_contract n hn v

/-- Pointwise anisotropic Pauli kinetic density `∑_a (‖P_n ∂_a f(x)‖² + α_d ‖(1 - P_n) ∂_a f(x)‖²)`
of a spinor field `f : Space d → Spinor` with respect to direction `n : Direction`. -/
def pauliKineticDensity (d : Dim) (n : Direction) (f : Space d → Spinor) (x : Space d) : ℝ :=
  ∑ a : Fin d.toNat, pauliTerm d n (fderiv ℝ f x (HubbardRegion.axis (d := d) a))

theorem pauliKineticDensity_le_gradSq (d : Dim) {n : Direction} (hn : ‖n‖ = 1)
    (f : Space d → Spinor) (x : Space d) :
    pauliKineticDensity d n f x ≤ gradSq f x :=
  Finset.sum_le_sum (fun _ _ => pauliTerm_le_norm_sq d hn _)

end PauliKineticBound

section PartitionOfUnity

/-- Spin-frame hypotheses of Lemma 3.1 on an open domain `D ⊆ Space d` equipped with a
unit direction field `n` and a locally finite quadratic partition of unity `∑_k θ_k² = 1`
on `D` such that `n` has oscillation at most `1` on every patch `D ∩ support (θ k)`. -/
structure SpinPartition (d : Dim) (ι : Type*) where
  D : Set (Space d)
  isOpen_D : IsOpen D
  n : Space d → Direction
  norm_n : ∀ x ∈ D, ‖n x‖ = 1
  θ : ι → Space d → ℝ
  locallyFinite_θ : ∀ x ∈ D, ∃ U ∈ 𝓝 x, {k : ι | (U ∩ Function.support (θ k)).Nonempty}.Finite
  sum_sq_θ : ∀ x ∈ D, ∑' k : ι, (θ k x) ^ 2 = 1
  osc_n : ∀ k : ι, ∀ x ∈ D ∩ Function.support (θ k),
    ∀ y ∈ D ∩ Function.support (θ k), ‖n x - n y‖ ≤ 1

/-- Phase-aligned spinor `χ_k : Space d → Spinor` associated to patch `D ∩ support (θ k)` and
extended by `0` outside of `D`, as in Lemma 3.1 of the paper. -/
def partitionSpinor {d : Dim} {ι : Type*} (D : Set (Space d)) (n : Space d → Direction)
    (θ : ι → Space d → ℝ) (k : ι) : Space d → Spinor :=
  D.indicator (patchSpinor (D ∩ Function.support (θ k)) n)

/-- Modulated spinor field `f_k(x) = (ψ(x) θ_k(x)) • χ_k(x)` of Lemma 3.1. -/
def modulatedSpinor {d : Dim} {ι : Type*} (D : Set (Space d)) (n : Space d → Direction)
    (θ : ι → Space d → ℝ) (ψ : Space d → ℝ) (k : ι) (x : Space d) : Spinor :=
  (ψ x * θ k x : ℝ) • partitionSpinor D n θ k x

private lemma nonempty_inter_support_of_mem_tsupport {X Y : Type*} [TopologicalSpace X]
    [Zero Y] {U : Set X} (hU : IsOpen U) {f : X → Y} {x : X}
    (hxU : x ∈ U) (hxf : x ∈ tsupport f) :
    (U ∩ Function.support f).Nonempty := by
  rw [tsupport, mem_closure_iff] at hxf
  obtain ⟨z, hzU, hzf⟩ := hxf U hU hxU
  exact ⟨z, hzU, hzf⟩

private lemma osc_at_tsupport_of_continuousAt {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} {f : Space d → ℝ} (hD : IsOpen D)
    (hn : ∀ z ∈ D, ‖n z‖ = 1)
    (hosc : ∀ y ∈ D ∩ Function.support f, ∀ z ∈ D ∩ Function.support f, ‖n y - n z‖ ≤ 1)
    {x : Space d} (hxD : x ∈ D) (hxf : x ∈ tsupport f) (hcont : ContinuousAt n x) :
    ‖n x - bloch (patchBaseSpinor (D ∩ Function.support f) n)‖ ≤ 1 := by
  classical
  let S := D ∩ Function.support f
  have hS : S.Nonempty := nonempty_inter_support_of_mem_tsupport hD hxD hxf
  have hbase : patchBaseSpinor S n = baseSpinor (n hS.some) := by
    simp only [patchBaseSpinor, hS, ↓reduceDIte]
  rw [hbase, baseSpinor_bloch (hn hS.some hS.some_mem.1)]
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let W := D ∩ Metric.ball x δ
  have hW_open : IsOpen W := hD.inter Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxD, Metric.mem_ball_self hδ⟩
  obtain ⟨z, ⟨hzD, hz_dist⟩, hzf⟩ := nonempty_inter_support_of_mem_tsupport hW_open hxW hxf
  have hzx : ‖n x - n z‖ < ε := by
    rw [norm_sub_rev]
    simpa only [dist_eq_norm] using hball hz_dist
  have hzy : ‖n z - n hS.some‖ ≤ 1 := hosc z ⟨hzD, hzf⟩ hS.some hS.some_mem
  have htri : ‖n x - n hS.some‖ ≤ ‖n x - n z‖ + ‖n z - n hS.some‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (n x - n z) (n z - n hS.some)
  linarith

private lemma spinor_norm_add_orthogonal_sq {u w : Spinor} (hu : ‖u‖ = 1)
    (horth : (⟪u, w⟫_ℂ).re = 0) (c b : ℝ) :
    ‖(c : ℝ) • u + (b : ℝ) • w‖ ^ 2 = c ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
  have hsub : (c : ℝ) • u + (b : ℝ) • w = (c : ℝ) • u - (-((b : ℝ) • w)) := by
    rw [sub_neg_eq_add]
  rw [hsub, spinor_norm_sub_sq]
  have hinner : (⟪(c : ℝ) • u, -((b : ℝ) • w)⟫_ℂ).re = 0 := by
    rw [inner_neg_right, Complex.neg_re, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right]
    simp [Complex.mul_re, horth]
  have hcu : ‖(c : ℝ) • u‖ ^ 2 = c ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, one_pow, mul_one]
  have hbw : ‖-((b : ℝ) • w)‖ ^ 2 = b ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hinner, hcu, hbw]
  ring

theorem partitionSpinor_eq_zero_of_notMem {d : Dim} {ι : Type*}
    (D : Set (Space d)) (n : Space d → Direction) (θ : ι → Space d → ℝ) (k : ι)
    {x : Space d} (hx : x ∉ D) :
    partitionSpinor D n θ k x = 0 :=
  Set.indicator_of_notMem hx _

theorem partitionSpinor_eq_patchSpinor {d : Dim} {ι : Type*}
    (D : Set (Space d)) (n : Space d → Direction) (θ : ι → Space d → ℝ) (k : ι)
    {x : Space d} (hx : x ∈ D) :
    partitionSpinor D n θ k x = patchSpinor (D ∩ Function.support (θ k)) n x :=
  Set.indicator_of_mem hx _

theorem partitionSpinor_norm {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    (k : ι) {x : Space d} (hx : x ∈ P.D ∩ Function.support (P.θ k)) :
    ‖partitionSpinor P.D P.n P.θ k x‖ = 1 := by
  rw [partitionSpinor_eq_patchSpinor _ _ _ _ hx.1]
  exact patchSpinor_norm (fun z hz => P.norm_n z hz.1) (P.osc_n k) hx

theorem partitionSpinor_pauliProject {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    (k : ι) {x : Space d} (hx : x ∈ P.D ∩ Function.support (P.θ k)) (v : Spinor) :
    pauliProject (P.n x) v =
      ⟪partitionSpinor P.D P.n P.θ k x, v⟫_ℂ • partitionSpinor P.D P.n P.θ k x := by
  rw [partitionSpinor_eq_patchSpinor _ _ _ _ hx.1]
  exact patchSpinor_pauliProject (fun z hz => P.norm_n z hz.1) (P.osc_n k) hx v

theorem partitionSpinor_norm_on_tsupport {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    (k : ι) {x : Space d} (hx : x ∈ P.D ∩ tsupport (P.θ k))
    (hcont : ContinuousAt P.n x) :
    ‖partitionSpinor P.D P.n P.θ k x‖ = 1 := by
  rw [partitionSpinor_eq_patchSpinor _ _ _ _ hx.1]
  exact spinFrameFrom_norm (patchBaseSpinor_norm (fun z hz => P.norm_n z hz.1))
    (P.norm_n x hx.1)
    (osc_at_tsupport_of_continuousAt P.isOpen_D P.norm_n (P.osc_n k) hx.1 hx.2 hcont)

theorem partitionSpinor_pauliProject_on_tsupport {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    (k : ι) {x : Space d} (hx : x ∈ P.D ∩ tsupport (P.θ k))
    (hcont : ContinuousAt P.n x) (v : Spinor) :
    pauliProject (P.n x) v =
      ⟪partitionSpinor P.D P.n P.θ k x, v⟫_ℂ • partitionSpinor P.D P.n P.θ k x := by
  rw [partitionSpinor_eq_patchSpinor _ _ _ _ hx.1]
  exact spinFrameFrom_pauliProject (patchBaseSpinor_norm (fun z hz => P.norm_n z hz.1))
    (P.norm_n x hx.1)
    (osc_at_tsupport_of_continuousAt P.isOpen_D P.norm_n (P.osc_n k) hx.1 hx.2 hcont) v

theorem partitionSpinor_lipschitzOnWith {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    {K : ℝ≥0} (hlip : LipschitzOnWith K P.n P.D) (k : ι) :
    LipschitzOnWith (frameLipNNReal * K) (partitionSpinor P.D P.n P.θ k)
      (P.D ∩ tsupport (P.θ k)) := by
  have hcont : ContinuousOn P.n P.D := hlip.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [partitionSpinor_eq_patchSpinor _ _ _ _ hx.1, partitionSpinor_eq_patchSpinor _ _ _ _ hy.1]
  simp only [dist_eq_norm, NNReal.coe_mul, coe_frameLipNNReal]
  have hsub := spinFrameFrom_sub_le
    (patchBaseSpinor_norm (fun z hz => P.norm_n z hz.1))
    (P.norm_n x hx.1) (P.norm_n y hy.1)
    (osc_at_tsupport_of_continuousAt P.isOpen_D P.norm_n (P.osc_n k) hx.1 hx.2
      (hcont.continuousAt (P.isOpen_D.mem_nhds hx.1)))
    (osc_at_tsupport_of_continuousAt P.isOpen_D P.norm_n (P.osc_n k) hy.1 hy.2
      (hcont.continuousAt (P.isOpen_D.mem_nhds hy.1)))
  calc
    ‖patchSpinor (P.D ∩ Function.support (P.θ k)) P.n x -
        patchSpinor (P.D ∩ Function.support (P.θ k)) P.n y‖
      ≤ frameLipConst * ‖P.n x - P.n y‖ := hsub
    _ ≤ frameLipConst * ((K : ℝ) * ‖x - y‖) := by
        refine mul_le_mul_of_nonneg_left ?_ frameLipConst_nonneg
        simpa only [dist_eq_norm] using
          (lipschitzOnWith_iff_dist_le_mul.mp hlip x hx.1 y hy.1)
    _ = frameLipConst * (K : ℝ) * ‖x - y‖ := by ring

/-- If `n` is constant on `S ⊆ D` (e.g. `D ∩ tsupport (θ k)` or `D ∩ support (θ k)`),
then `χ_k` is constant on `S`, matching Lemma 3.1. -/
theorem partitionSpinor_constOn {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    (k : ι) {S : Set (Space d)} (hS : S ⊆ P.D) (hconst : ∀ x ∈ S, ∀ y ∈ S, P.n x = P.n y) :
    ∀ x ∈ S, ∀ y ∈ S,
      partitionSpinor P.D P.n P.θ k x = partitionSpinor P.D P.n P.θ k y := by
  intro x hx y hy
  rw [partitionSpinor_eq_patchSpinor _ _ _ _ (hS hx),
    partitionSpinor_eq_patchSpinor _ _ _ _ (hS hy)]
  exact patchSpinor_eq_of_eq _ P.n (hconst x hx y hy)

/-- Extract an open neighborhood `U ⊆ D` of `x ∈ D` and a finite active index set `s : Finset ι`
outside of which all `θ k` vanish on `U`. -/
private lemma SpinPartition.local_finset {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    {x : Space d} (hx : x ∈ P.D) :
    ∃ (U : Set (Space d)) (s : Finset ι),
      IsOpen U ∧ x ∈ U ∧ U ⊆ P.D ∧
      ∀ k : ι, k ∉ s → ∀ y ∈ U, y ∉ tsupport (P.θ k) := by
  obtain ⟨V, hV, hfin⟩ := P.locallyFinite_θ x hx
  obtain ⟨W, hWV, hW_open, hxW⟩ := mem_nhds_iff.mp hV
  let U := W ∩ P.D
  have hU_open : IsOpen U := hW_open.inter P.isOpen_D
  have hU_fin : {k : ι | (U ∩ Function.support (P.θ k)).Nonempty}.Finite :=
    hfin.subset (fun k hk => hk.mono (inter_subset_inter_left _ (inter_subset_left.trans hWV)))
  refine ⟨U, hU_fin.toFinset, hU_open, ⟨hxW, hx⟩, inter_subset_right, ?_⟩
  intro k hk y hyU hy_ts
  apply hk
  rw [Set.Finite.mem_toFinset]
  exact nonempty_inter_support_of_mem_tsupport hU_open hyU hy_ts

/-- Fibrewise Pauli projector decomposition `∑_k θ_k(x)² |χ_k(x)⟩⟨χ_k(x)| v = P_{n(x)} v` on `D`. -/
theorem tsum_partitionSpinor_project {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    {x : Space d} (hx : x ∈ P.D) (v : Spinor) :
    ∑' k : ι, ((P.θ k x) ^ 2 : ℝ) •
      (⟪partitionSpinor P.D P.n P.θ k x, v⟫_ℂ • partitionSpinor P.D P.n P.θ k x) =
      pauliProject (P.n x) v := by
  obtain ⟨U, s, _, hxU, _, hs⟩ := P.local_finset hx
  have hterm : ∀ k : ι,
      ((P.θ k x) ^ 2 : ℝ) •
        (⟪partitionSpinor P.D P.n P.θ k x, v⟫_ℂ • partitionSpinor P.D P.n P.θ k x) =
      ((P.θ k x) ^ 2 : ℝ) • pauliProject (P.n x) v := by
    intro k
    by_cases hθ : P.θ k x = 0
    · simp [hθ]
    · rw [← partitionSpinor_pauliProject P k ⟨hx, hθ⟩ v]
  simp_rw [hterm]
  have hzero_out : ∀ k : ι, k ∉ s → (P.θ k x) ^ 2 = 0 := by
    intro k hk
    have h0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport (hs k hk x hxU)).1
    simp [h0]
  have htsum_vec :
      (∑' k : ι, ((P.θ k x) ^ 2 : ℝ) • pauliProject (P.n x) v) =
        ∑ k ∈ s, ((P.θ k x) ^ 2 : ℝ) • pauliProject (P.n x) v :=
    tsum_eq_sum (fun k hk => by simp [hzero_out k hk])
  have hsum : ∑ k ∈ s, (P.θ k x) ^ 2 = 1 := by
    have hts : (∑' k : ι, (P.θ k x) ^ 2) = ∑ k ∈ s, (P.θ k x) ^ 2 := tsum_eq_sum hzero_out
    rw [← hts, P.sum_sq_θ x hx]
  rw [htsum_vec, ← Finset.sum_smul, hsum, one_smul]

/-- Fibrewise quadratic-form identity underlying `0 ≤ Γ' ≤ (1/2) 1_D (1 + n · σ)`:
`∑_k θ_k(x)² |⟪χ_k(x), v⟫|² = 1_D(x) ‖P_{n(x)} v‖²` for every `x : Space d` and `v : Spinor`. -/
theorem tsum_partitionSpinor_quadForm {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    (x : Space d) (v : Spinor) :
    ∑' k : ι, (P.θ k x) ^ 2 * ‖⟪partitionSpinor P.D P.n P.θ k x, v⟫_ℂ‖ ^ 2 =
      P.D.indicator (fun y => ‖pauliProject (P.n y) v‖ ^ 2) x := by
  by_cases hx : x ∈ P.D
  · rw [Set.indicator_of_mem hx]
    obtain ⟨U, s, _, hxU, _, hs⟩ := P.local_finset hx
    have hterm : ∀ k : ι,
        (P.θ k x) ^ 2 * ‖⟪partitionSpinor P.D P.n P.θ k x, v⟫_ℂ‖ ^ 2 =
          (P.θ k x) ^ 2 * ‖pauliProject (P.n x) v‖ ^ 2 := by
      intro k
      by_cases hθ : P.θ k x = 0
      · simp [hθ]
      · have hproj := partitionSpinor_pauliProject P k ⟨hx, hθ⟩ v
        have hnorm := partitionSpinor_norm P k ⟨hx, hθ⟩
        have hlen : ‖pauliProject (P.n x) v‖ = ‖⟪partitionSpinor P.D P.n P.θ k x, v⟫_ℂ‖ := by
          rw [hproj, norm_smul, hnorm, mul_one]
        rw [hlen]
    simp_rw [hterm]
    have hzero_out : ∀ k : ι, k ∉ s → (P.θ k x) ^ 2 = 0 := by
      intro k hk
      have h0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport (hs k hk x hxU)).1
      simp [h0]
    have htsum_qf :
        (∑' k : ι, (P.θ k x) ^ 2 * ‖pauliProject (P.n x) v‖ ^ 2) =
          ∑ k ∈ s, (P.θ k x) ^ 2 * ‖pauliProject (P.n x) v‖ ^ 2 :=
      tsum_eq_sum (fun k hk => by simp [hzero_out k hk])
    have hsum : ∑ k ∈ s, (P.θ k x) ^ 2 = 1 := by
      have hts : (∑' k : ι, (P.θ k x) ^ 2) = ∑ k ∈ s, (P.θ k x) ^ 2 := tsum_eq_sum hzero_out
      rw [← hts, P.sum_sq_θ x hx]
    rw [htsum_qf, ← Finset.sum_mul, hsum, one_mul]
  · simp [partitionSpinor_eq_zero_of_notMem P.D P.n P.θ _ hx, hx]

/-- Total squared norm of the modulated spinors `f_k = (ψ θ_k) • χ_k`:
`∑_k ‖f_k(x)‖² = ψ(x)²` on `D` (and everywhere when `support ψ ⊆ D`). -/
theorem tsum_modulatedSpinor_norm_sq_on {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    (ψ : Space d → ℝ) {x : Space d} (hx : x ∈ P.D) :
    ∑' k : ι, ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2 = (ψ x) ^ 2 := by
  obtain ⟨U, s, _, hxU, _, hs⟩ := P.local_finset hx
  have hterm : ∀ k : ι, ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2 = (ψ x) ^ 2 * (P.θ k x) ^ 2 := by
    intro k
    by_cases hθ : P.θ k x = 0
    · simp [modulatedSpinor, hθ]
    · unfold modulatedSpinor
      rw [norm_smul, Real.norm_eq_abs, partitionSpinor_norm P k ⟨hx, hθ⟩, mul_one, sq_abs, mul_pow]
  simp_rw [hterm]
  have hzero_out : ∀ k : ι, k ∉ s → (P.θ k x) ^ 2 = 0 := by
    intro k hk
    have h0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport (hs k hk x hxU)).1
    simp [h0]
  have htsum_mod :
      (∑' k : ι, (ψ x) ^ 2 * (P.θ k x) ^ 2) = ∑ k ∈ s, (ψ x) ^ 2 * (P.θ k x) ^ 2 :=
    tsum_eq_sum (fun k hk => by simp [hzero_out k hk])
  have hsum : ∑ k ∈ s, (P.θ k x) ^ 2 = 1 := by
    have hts : (∑' k : ι, (P.θ k x) ^ 2) = ∑ k ∈ s, (P.θ k x) ^ 2 := tsum_eq_sum hzero_out
    rw [← hts, P.sum_sq_θ x hx]
  rw [htsum_mod, ← Finset.mul_sum, hsum, mul_one]

theorem tsum_modulatedSpinor_norm_sq {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    {ψ : Space d → ℝ} (hψ : Function.support ψ ⊆ P.D) (x : Space d) :
    ∑' k : ι, ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2 = (ψ x) ^ 2 := by
  by_cases hx : x ∈ P.D
  · exact tsum_modulatedSpinor_norm_sq_on P ψ hx
  · have hψ0 : ψ x = 0 := by
      by_contra hne
      exact hx (hψ hne)
    simp [modulatedSpinor, hψ0]

/-- Vanishing of the partition-of-unity cross term `∑_k θ_k(x) ∂_v θ_k(x) = 0` on `D`. -/
theorem tsum_theta_mul_fderiv_eq_zero {d : Dim} {ι : Type*} (P : SpinPartition d ι)
    {x : Space d} (hx : x ∈ P.D) (hdθ : ∀ k : ι, DifferentiableAt ℝ (P.θ k) x)
    (v : Space d) :
    ∑' k : ι, P.θ k x * fderiv ℝ (P.θ k) x v = 0 := by
  obtain ⟨U, s, hU_open, hxU, hUD, hs⟩ := P.local_finset hx
  have hzero_out : ∀ k : ι, k ∉ s → P.θ k x * fderiv ℝ (P.θ k) x v = 0 := by
    intro k hk
    have h0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport (hs k hk x hxU)).1
    simp [h0]
  have hts :
      (∑' k : ι, P.θ k x * fderiv ℝ (P.θ k) x v) =
        ∑ k ∈ s, P.θ k x * fderiv ℝ (P.θ k) x v :=
    tsum_eq_sum hzero_out
  rw [hts]
  let hline : ℝ → Space d := fun t => x + t • v
  have hline_cont : Continuous hline :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_one : (fun t : ℝ => ∑ k ∈ s, (P.θ k (hline t)) ^ 2) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    have hmem : hline ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      (hU_open.preimage hline_cont).mem_nhds (by simpa [hline] using hxU)
    filter_upwards [hmem] with t htU
    have hsum_eq : (∑' k : ι, (P.θ k (hline t)) ^ 2) = ∑ k ∈ s, (P.θ k (hline t)) ^ 2 :=
      tsum_eq_sum (fun k hk => by
        have h0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport (hs k hk (hline t) htU)).1
        simp [h0])
    rw [← hsum_eq, P.sum_sq_θ (hline t) (hUD htU)]
  have hderiv_zero :
      HasDerivAt (fun t : ℝ => ∑ k ∈ s, (P.θ k (hline t)) ^ 2) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev_one
  have hderiv_sum :
      HasDerivAt (fun t : ℝ => ∑ k ∈ s, (P.θ k (hline t)) ^ 2)
        (∑ k ∈ s, 2 * P.θ k x * fderiv ℝ (P.θ k) x v) 0 := by
    have h := HasDerivAt.sum (u := s) (fun k _ => by
      have hk : HasDerivAt (fun t : ℝ => P.θ k (hline t)) (fderiv ℝ (P.θ k) x v) 0 :=
        (hdθ k).hasFDerivAt.hasLineDerivAt v
      have hk2 := hk.pow 2
      have h0 : hline 0 = x := by simp [hline]
      rw [h0, pow_one] at hk2
      exact hk2)
    have hfn :
        (∑ k ∈ s, (fun t : ℝ => P.θ k (hline t)) ^ 2) =
          fun t : ℝ => ∑ k ∈ s, (P.θ k (hline t)) ^ 2 := by
      ext t
      simp
    rw [hfn] at h
    exact h
  have heq : ∑ k ∈ s, 2 * (P.θ k x * fderiv ℝ (P.θ k) x v) = 0 := by
    simpa only [mul_assoc] using hderiv_sum.unique hderiv_zero
  rw [← Finset.mul_sum] at heq
  linarith

/-- Single-patch directional derivative expansion for `f_k = (ψ θ_k) • χ_k` at `x ∈ D`,
using the vanishing of the real Berry connection `(⟪χ_k x, ∂_v χ_k x⟫_ℂ).re = 0`. -/
private lemma norm_fderiv_modulatedSpinor_sq_eq {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} {x : Space d} (hx : x ∈ P.D)
    (hdn : DifferentiableAt ℝ P.n x) (hdψ : DifferentiableAt ℝ ψ x)
    (k : ι) (hdθ : DifferentiableAt ℝ (P.θ k) x) (v : Space d) :
    ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x v‖ ^ 2 =
      (fderiv ℝ ψ x v * P.θ k x + ψ x * fderiv ℝ (P.θ k) x v) ^ 2 +
        (ψ x) ^ 2 * (P.θ k x) ^ 2 *
          ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2 ∧
    (P.θ k x) ^ 2 * ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2 ≤
      (1 / 3 : ℝ) * (P.θ k x) ^ 2 * ‖fderiv ℝ P.n x v‖ ^ 2 := by
  by_cases hts : x ∈ tsupport (P.θ k)
  · let S := P.D ∩ Function.support (P.θ k)
    let gk := patchSpinor S P.n
    have hχ_ev : partitionSpinor P.D P.n P.θ k =ᶠ[𝓝 x] gk := by
      filter_upwards [P.isOpen_D.mem_nhds hx] with z hz
      exact partitionSpinor_eq_patchSpinor P.D P.n P.θ k hz
    have hf_ev : modulatedSpinor P.D P.n P.θ ψ k =ᶠ[𝓝 x] fun z => (ψ z * P.θ k z : ℝ) • gk z := by
      filter_upwards [hχ_ev] with z hz
      simp only [modulatedSpinor, hz]
    have hχ₀ : ‖patchBaseSpinor S P.n‖ = 1 :=
      patchBaseSpinor_norm (fun z hz => P.norm_n z hz.1)
    have hoscx : ‖P.n x - bloch (patchBaseSpinor S P.n)‖ ≤ 1 :=
      osc_at_tsupport_of_continuousAt P.isOpen_D P.norm_n (P.osc_n k) hx hts hdn.continuousAt
    have hnx : ‖P.n x‖ = 1 := P.norm_n x hx
    have hgk_norm : ‖gk x‖ = 1 := spinFrameFrom_norm hχ₀ hnx hoscx
    have hdgk : DifferentiableAt ℝ gk x := differentiableAt_spinFrameFrom hχ₀ hnx hoscx hdn
    have hberry : (⟪gk x, fderiv ℝ gk x v⟫_ℂ).re = 0 :=
      re_inner_fderiv_spinFrameFrom_eq_zero hχ₀ hnx hoscx hdn v
    have hgk_bound : ‖fderiv ℝ gk x v‖ ^ 2 ≤ (1 / 3 : ℝ) * ‖fderiv ℝ P.n x v‖ ^ 2 :=
      norm_fderiv_spinFrameFrom_sq_le hχ₀ hnx hoscx hdn v
    rw [hχ_ev.fderiv_eq, hf_ev.fderiv_eq]
    refine ⟨?_, ?_⟩
    · let hline : ℝ → Space d := fun t => x + t • v
      have hdψ_l : HasDerivAt (fun t : ℝ => ψ (hline t)) (fderiv ℝ ψ x v) 0 :=
        hdψ.hasFDerivAt.hasLineDerivAt v
      have hdθ_l : HasDerivAt (fun t : ℝ => P.θ k (hline t)) (fderiv ℝ (P.θ k) x v) 0 :=
        hdθ.hasFDerivAt.hasLineDerivAt v
      have hdg_l : HasDerivAt (fun t : ℝ => gk (hline t)) (fderiv ℝ gk x v) 0 :=
        hdgk.hasFDerivAt.hasLineDerivAt v
      have hdf : DifferentiableAt ℝ (fun z => (ψ z * P.θ k z : ℝ) • gk z) x :=
        (hdψ.mul hdθ).smul hdgk
      have hdf_l :
          HasDerivAt (fun t : ℝ => (ψ (hline t) * P.θ k (hline t) : ℝ) • gk (hline t))
            (fderiv ℝ (fun z => (ψ z * P.θ k z : ℝ) • gk z) x v) 0 :=
        hdf.hasFDerivAt.hasLineDerivAt v
      have hprod_l := (hdψ_l.mul hdθ_l).smul hdg_l
      have hfd_eq :
          fderiv ℝ (fun z => (ψ z * P.θ k z : ℝ) • gk z) x v =
            (fderiv ℝ ψ x v * P.θ k x + ψ x * fderiv ℝ (P.θ k) x v : ℝ) • gk x +
              (ψ x * P.θ k x : ℝ) • fderiv ℝ gk x v := by
        have hu := hdf_l.unique hprod_l
        simpa only [Pi.mul_apply, hline, zero_smul, add_zero, add_comm] using hu
      rw [hfd_eq, spinor_norm_add_orthogonal_sq hgk_norm hberry, mul_pow]
    · calc
        (P.θ k x) ^ 2 * ‖fderiv ℝ gk x v‖ ^ 2
          ≤ (P.θ k x) ^ 2 * ((1 / 3 : ℝ) * ‖fderiv ℝ P.n x v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgk_bound (sq_nonneg _)
        _ = (1 / 3 : ℝ) * (P.θ k x) ^ 2 * ‖fderiv ℝ P.n x v‖ ^ 2 := by ring
  · have hnhds : (tsupport (P.θ k))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hts
    have hθ_ev : P.θ k =ᶠ[𝓝 x] (0 : Space d → ℝ) := by
      filter_upwards [hnhds] with z hz
      by_contra hne
      exact hz (subset_closure hne)
    have hf_ev : modulatedSpinor P.D P.n P.θ ψ k =ᶠ[𝓝 x] (0 : Space d → Spinor) := by
      filter_upwards [hθ_ev] with z hz
      simp [modulatedSpinor, hz]
    have hθ0 : P.θ k x = 0 := hθ_ev.eq_of_nhds
    have hdθ0 : fderiv ℝ (P.θ k) x = 0 := by
      rw [hθ_ev.fderiv_eq]
      exact (hasFDerivAt_const (0 : ℝ) x).fderiv
    have hdf0 : fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
      rw [hf_ev.fderiv_eq]
      exact (hasFDerivAt_const (0 : Spinor) x).fderiv
    simp [hθ0, hdθ0, hdf0]

/-- Directional derivative decoupling identity of Lemma 3.1 on `D`:
`∑_k ‖∂_v(ψ θ_k χ_k)(x)‖² = (∂_v ψ(x))² + ψ(x)² ∑_k (∂_v θ_k(x))² + ψ(x)² ∑_k θ_k(x)² ‖∂_v χ_k(x)‖²`. -/
theorem tsum_norm_fderiv_modulatedSpinor_sq_eq_on {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} {x : Space d} (hx : x ∈ P.D)
    (hdn : DifferentiableAt ℝ P.n x) (hdψ : DifferentiableAt ℝ ψ x)
    (hdθ : ∀ k : ι, DifferentiableAt ℝ (P.θ k) x) (v : Space d) :
    ∑' k : ι, ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x v‖ ^ 2 =
      (fderiv ℝ ψ x v) ^ 2 +
        (ψ x) ^ 2 * (∑' k : ι, (fderiv ℝ (P.θ k) x v) ^ 2) +
        (ψ x) ^ 2 * (∑' k : ι, (P.θ k x) ^ 2 *
          ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2) := by
  obtain ⟨U, s, _, hxU, _, hs⟩ := P.local_finset hx
  have hθ_out : ∀ k : ι, k ∉ s → P.θ k x = 0 ∧ fderiv ℝ (P.θ k) x v = 0 := by
    intro k hk
    have hnot := hs k hk x hxU
    have hnhds : (tsupport (P.θ k))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hnot
    have hev : P.θ k =ᶠ[𝓝 x] (0 : Space d → ℝ) := by
      filter_upwards [hnhds] with z hz
      by_contra hne
      exact hz (subset_closure hne)
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [hev.fderiv_eq]
    simp
  have hf_out : ∀ k : ι, k ∉ s → ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x v‖ ^ 2 = 0 := by
    intro k hk
    rw [(norm_fderiv_modulatedSpinor_sq_eq P hx hdn hdψ k (hdθ k) v).1,
      (hθ_out k hk).1, (hθ_out k hk).2]
    ring
  have hts1 :
      (∑' k : ι, ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x v‖ ^ 2) =
        ∑ k ∈ s, ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x v‖ ^ 2 :=
    tsum_eq_sum hf_out
  have hts2 :
      (∑' k : ι, (fderiv ℝ (P.θ k) x v) ^ 2) = ∑ k ∈ s, (fderiv ℝ (P.θ k) x v) ^ 2 :=
    tsum_eq_sum (fun k hk => by simp [(hθ_out k hk).2])
  have hts3 :
      (∑' k : ι, (P.θ k x) ^ 2 * ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2) =
        ∑ k ∈ s, (P.θ k x) ^ 2 * ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2 :=
    tsum_eq_sum (fun k hk => by simp [(hθ_out k hk).1])
  rw [hts1, hts2, hts3]
  have hsum_θ_sq : ∑ k ∈ s, (P.θ k x) ^ 2 = 1 := by
    have hts : (∑' k : ι, (P.θ k x) ^ 2) = ∑ k ∈ s, (P.θ k x) ^ 2 :=
      tsum_eq_sum (fun k hk => by simp [(hθ_out k hk).1])
    rw [← hts, P.sum_sq_θ x hx]
  have hsum_cross : ∑ k ∈ s, P.θ k x * fderiv ℝ (P.θ k) x v = 0 := by
    have hts :
        (∑' k : ι, P.θ k x * fderiv ℝ (P.θ k) x v) =
          ∑ k ∈ s, P.θ k x * fderiv ℝ (P.θ k) x v :=
      tsum_eq_sum (fun k hk => by simp [(hθ_out k hk).1])
    rw [← hts, tsum_theta_mul_fderiv_eq_zero P hx hdθ v]
  have hterm : ∀ k ∈ s,
      ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x v‖ ^ 2 =
        (fderiv ℝ ψ x v) ^ 2 * (P.θ k x) ^ 2 +
          2 * fderiv ℝ ψ x v * ψ x * (P.θ k x * fderiv ℝ (P.θ k) x v) +
          (ψ x) ^ 2 * (fderiv ℝ (P.θ k) x v) ^ 2 +
          (ψ x) ^ 2 * ((P.θ k x) ^ 2 *
            ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2) := by
    intro k _
    rw [(norm_fderiv_modulatedSpinor_sq_eq P hx hdn hdψ k (hdθ k) v).1]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_θ_sq, hsum_cross]
  ring

theorem tsum_norm_fderiv_modulatedSpinor_sq_le_on {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} {x : Space d} (hx : x ∈ P.D)
    (hdn : DifferentiableAt ℝ P.n x) (hdψ : DifferentiableAt ℝ ψ x)
    (hdθ : ∀ k : ι, DifferentiableAt ℝ (P.θ k) x) (v : Space d) :
    ∑' k : ι, ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x v‖ ^ 2 ≤
      (fderiv ℝ ψ x v) ^ 2 +
        (1 / 3 : ℝ) * (ψ x) ^ 2 * ‖fderiv ℝ P.n x v‖ ^ 2 +
        (ψ x) ^ 2 * (∑' k : ι, (fderiv ℝ (P.θ k) x v) ^ 2) := by
  rw [tsum_norm_fderiv_modulatedSpinor_sq_eq_on P hx hdn hdψ hdθ v]
  obtain ⟨U, s, _, hxU, _, hs⟩ := P.local_finset hx
  have hθ_out : ∀ k : ι, k ∉ s → (P.θ k x) ^ 2 = 0 := by
    intro k hk
    have h0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport (hs k hk x hxU)).1
    simp [h0]
  have hsum_θ_sq : ∑ k ∈ s, (P.θ k x) ^ 2 = 1 := by
    have hts : (∑' k : ι, (P.θ k x) ^ 2) = ∑ k ∈ s, (P.θ k x) ^ 2 := tsum_eq_sum hθ_out
    rw [← hts, P.sum_sq_θ x hx]
  have hχ_le :
      ∑' k : ι, (P.θ k x) ^ 2 * ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2 ≤
        (1 / 3 : ℝ) * ‖fderiv ℝ P.n x v‖ ^ 2 := by
    have hts :
        (∑' k : ι, (P.θ k x) ^ 2 * ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2) =
          ∑ k ∈ s, (P.θ k x) ^ 2 * ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2 :=
      tsum_eq_sum (fun k hk => by simp [hθ_out k hk])
    rw [hts]
    calc
      ∑ k ∈ s, (P.θ k x) ^ 2 * ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x v‖ ^ 2
        ≤ ∑ k ∈ s, (1 / 3 : ℝ) * (P.θ k x) ^ 2 * ‖fderiv ℝ P.n x v‖ ^ 2 :=
          Finset.sum_le_sum (fun k _ =>
            (norm_fderiv_modulatedSpinor_sq_eq P hx hdn hdψ k (hdθ k) v).2)
      _ = (1 / 3 : ℝ) * (∑ k ∈ s, (P.θ k x) ^ 2) * ‖fderiv ℝ P.n x v‖ ^ 2 := by
          simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (1 / 3 : ℝ) * ‖fderiv ℝ P.n x v‖ ^ 2 := by rw [hsum_θ_sq, mul_one]
  have hscaled := mul_le_mul_of_nonneg_left hχ_le (sq_nonneg (ψ x))
  linarith

/-- Exact gradient-squared decoupling identity of Lemma 3.1 on `D` (paper lines 283–285):
`∑_k |∇(ψ θ_k χ_k)|² = |∇ψ|² + ψ² ∑_k |∇θ_k|² + ψ² ∑_k θ_k² |∇χ_k|²`. -/
theorem tsum_gradSq_modulatedSpinor_eq_on {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} {x : Space d} (hx : x ∈ P.D)
    (hdn : DifferentiableAt ℝ P.n x) (hdψ : DifferentiableAt ℝ ψ x)
    (hdθ : ∀ k : ι, DifferentiableAt ℝ (P.θ k) x) :
    ∑' k : ι, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x =
      gradSq ψ x +
        (ψ x) ^ 2 * (∑' k : ι, gradSq (P.θ k) x) +
        (ψ x) ^ 2 * (∑' k : ι, (P.θ k x) ^ 2 *
          gradSq (partitionSpinor P.D P.n P.θ k) x) := by
  obtain ⟨U, s, _, hxU, _, hs⟩ := P.local_finset hx
  have hθ_out : ∀ k : ι, k ∉ s → P.θ k x = 0 ∧ gradSq (P.θ k) x = 0 :=
    fun k hk => eq_zero_and_gradSq_eq_zero_of_notMem_tsupport (hs k hk x hxU)
  have hf_out : ∀ k : ι, k ∉ s → gradSq (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
    intro k hk
    unfold gradSq
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have hnot := hs k hk x hxU
    have hnhds : (tsupport (P.θ k))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hnot
    have hev : modulatedSpinor P.D P.n P.θ ψ k =ᶠ[𝓝 x] (0 : Space d → Spinor) := by
      filter_upwards [hnhds] with z hz
      have hz0 : P.θ k z = 0 := by
        by_contra hne
        exact hz (subset_closure hne)
      simp [modulatedSpinor, hz0]
    rw [hev.fderiv_eq]
    simp
  have hts_f :
      (∑' k : ι, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x) =
        ∑ k ∈ s, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x :=
    tsum_eq_sum hf_out
  have hts_θ : (∑' k : ι, gradSq (P.θ k) x) = ∑ k ∈ s, gradSq (P.θ k) x :=
    tsum_eq_sum (fun k hk => (hθ_out k hk).2)
  have hts_χ :
      (∑' k : ι, (P.θ k x) ^ 2 * gradSq (partitionSpinor P.D P.n P.θ k) x) =
        ∑ k ∈ s, (P.θ k x) ^ 2 * gradSq (partitionSpinor P.D P.n P.θ k) x :=
    tsum_eq_sum (fun k hk => by simp [(hθ_out k hk).1])
  rw [hts_f, hts_θ, hts_χ]
  unfold gradSq
  rw [Finset.sum_comm]
  have haxis : ∀ a : Fin d.toNat,
      ∑ k ∈ s, ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x (HubbardRegion.axis (d := d) a)‖ ^ 2 =
        (fderiv ℝ ψ x (HubbardRegion.axis (d := d) a)) ^ 2 +
          (ψ x) ^ 2 * (∑ k ∈ s, (fderiv ℝ (P.θ k) x (HubbardRegion.axis (d := d) a)) ^ 2) +
          (ψ x) ^ 2 * (∑ k ∈ s, (P.θ k x) ^ 2 *
            ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x (HubbardRegion.axis (d := d) a)‖ ^ 2) := by
    intro a
    have hts := tsum_norm_fderiv_modulatedSpinor_sq_eq_on P hx hdn hdψ hdθ
      (HubbardRegion.axis (d := d) a)
    have h1 :
        ∑' k : ι,
          ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x (HubbardRegion.axis (d := d) a)‖ ^ 2 =
        ∑ k ∈ s,
          ‖fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x (HubbardRegion.axis (d := d) a)‖ ^ 2 :=
      tsum_eq_sum (fun k hk => by
        have h0 := hf_out k hk
        unfold gradSq at h0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 a
          (Finset.mem_univ a))
    have h2 :
        ∑' k : ι, (fderiv ℝ (P.θ k) x (HubbardRegion.axis (d := d) a)) ^ 2 =
        ∑ k ∈ s, (fderiv ℝ (P.θ k) x (HubbardRegion.axis (d := d) a)) ^ 2 :=
      tsum_eq_sum (fun k hk => by
        have h0 := (hθ_out k hk).2
        unfold gradSq at h0
        have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 a
          (Finset.mem_univ a)
        simpa [Real.norm_eq_abs, sq_abs] using ha0)
    have h3 :
        ∑' k : ι, (P.θ k x) ^ 2 *
          ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x (HubbardRegion.axis (d := d) a)‖ ^ 2 =
        ∑ k ∈ s, (P.θ k x) ^ 2 *
          ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x (HubbardRegion.axis (d := d) a)‖ ^ 2 :=
      tsum_eq_sum (fun k hk => by simp [(hθ_out k hk).1])
    rw [h1, h2, h3] at hts
    exact hts
  rw [Finset.sum_congr rfl (fun a _ => haxis a)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]
  have hswap1 :
      ∑ a : Fin d.toNat, ∑ k ∈ s, (fderiv ℝ (P.θ k) x (HubbardRegion.axis (d := d) a)) ^ 2 =
        ∑ k ∈ s, ∑ a : Fin d.toNat, (fderiv ℝ (P.θ k) x (HubbardRegion.axis (d := d) a)) ^ 2 :=
    Finset.sum_comm
  have hswap2 :
      ∑ a : Fin d.toNat, ∑ k ∈ s, (P.θ k x) ^ 2 *
          ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x (HubbardRegion.axis (d := d) a)‖ ^ 2 =
        ∑ k ∈ s, (P.θ k x) ^ 2 * ∑ a : Fin d.toNat,
          ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x (HubbardRegion.axis (d := d) a)‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
  rw [hswap1, hswap2]

/-- Sharp gradient-squared kinetic inequality of Lemma 3.1 on `D`:
`∑_k |∇(ψ θ_k χ_k)(x)|² ≤ |∇ψ(x)|² + (1 / 3) ψ(x)² |∇n(x)|² + ψ(x)² ∑_k |∇θ_k(x)|²`. -/
theorem tsum_gradSq_modulatedSpinor_le_on {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} {x : Space d} (hx : x ∈ P.D)
    (hdn : DifferentiableAt ℝ P.n x) (hdψ : DifferentiableAt ℝ ψ x)
    (hdθ : ∀ k : ι, DifferentiableAt ℝ (P.θ k) x) :
    ∑' k : ι, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x ≤
      gradSq ψ x +
        (1 / 3 : ℝ) * (ψ x) ^ 2 * gradSq P.n x +
        (ψ x) ^ 2 * (∑' k : ι, gradSq (P.θ k) x) := by
  obtain ⟨U, s, _, hxU, _, hs⟩ := P.local_finset hx
  have hθ_out : ∀ k : ι, k ∉ s → P.θ k x = 0 ∧ gradSq (P.θ k) x = 0 :=
    fun k hk => eq_zero_and_gradSq_eq_zero_of_notMem_tsupport (hs k hk x hxU)
  rw [tsum_gradSq_modulatedSpinor_eq_on P hx hdn hdψ hdθ]
  have hχ_le :
      ∑' k : ι, (P.θ k x) ^ 2 * gradSq (partitionSpinor P.D P.n P.θ k) x ≤
        (1 / 3 : ℝ) * gradSq P.n x := by
    have hts_χ :
        (∑' k : ι, (P.θ k x) ^ 2 * gradSq (partitionSpinor P.D P.n P.θ k) x) =
          ∑ k ∈ s, (P.θ k x) ^ 2 * gradSq (partitionSpinor P.D P.n P.θ k) x :=
      tsum_eq_sum (fun k hk => by simp [(hθ_out k hk).1])
    rw [hts_χ]
    have hsum_θ_sq : ∑ k ∈ s, (P.θ k x) ^ 2 = 1 := by
      have hts : (∑' k : ι, (P.θ k x) ^ 2) = ∑ k ∈ s, (P.θ k x) ^ 2 :=
        tsum_eq_sum (fun k hk => by simp [(hθ_out k hk).1])
      rw [← hts, P.sum_sq_θ x hx]
    calc
      ∑ k ∈ s, (P.θ k x) ^ 2 * gradSq (partitionSpinor P.D P.n P.θ k) x
        = ∑ a : Fin d.toNat, ∑ k ∈ s, (P.θ k x) ^ 2 *
            ‖fderiv ℝ (partitionSpinor P.D P.n P.θ k) x (HubbardRegion.axis (d := d) a)‖ ^ 2 := by
            unfold gradSq
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ ≤ ∑ a : Fin d.toNat, ∑ k ∈ s,
            (1 / 3 : ℝ) * (P.θ k x) ^ 2 *
              ‖fderiv ℝ P.n x (HubbardRegion.axis (d := d) a)‖ ^ 2 :=
            Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun k _ =>
              (norm_fderiv_modulatedSpinor_sq_eq P hx hdn hdψ k (hdθ k)
                (HubbardRegion.axis (d := d) a)).2))
      _ = ∑ a : Fin d.toNat,
            (1 / 3 : ℝ) * (∑ k ∈ s, (P.θ k x) ^ 2) *
              ‖fderiv ℝ P.n x (HubbardRegion.axis (d := d) a)‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (1 / 3 : ℝ) * gradSq P.n x := by
            simp_rw [hsum_θ_sq, mul_one, ← Finset.mul_sum]
            rfl
  have hscaled := mul_le_mul_of_nonneg_left hχ_le (sq_nonneg (ψ x))
  linarith

/-- Global gradient-squared inequality on all of `Space d` when `tsupport ψ ⊆ D`
(requiring differentiability only on `tsupport ψ`). -/
theorem tsum_gradSq_modulatedSpinor_le {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} (hψ_supp : tsupport ψ ⊆ P.D)
    (x : Space d)
    (hdn : x ∈ tsupport ψ → DifferentiableAt ℝ P.n x)
    (hdψ : x ∈ tsupport ψ → DifferentiableAt ℝ ψ x)
    (hdθ : x ∈ tsupport ψ → ∀ k : ι, DifferentiableAt ℝ (P.θ k) x) :
    ∑' k : ι, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x ≤
      gradSq ψ x +
        (1 / 3 : ℝ) * (ψ x) ^ 2 * gradSq P.n x +
        (ψ x) ^ 2 * (∑' k : ι, gradSq (P.θ k) x) := by
  by_cases hx_ts : x ∈ tsupport ψ
  · exact tsum_gradSq_modulatedSpinor_le_on P (hψ_supp hx_ts) (hdn hx_ts) (hdψ hx_ts) (hdθ hx_ts)
  · have hψ0 := eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hx_ts
    have hf0 : ∀ k : ι, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
      intro k
      have hnot_fk : x ∉ tsupport (modulatedSpinor P.D P.n P.θ ψ k) := by
        intro hmem
        apply hx_ts
        refine closure_mono (fun z hz => ?_) hmem
        intro hψz
        apply hz
        simp [modulatedSpinor, hψz]
      exact (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hnot_fk).2
    simp [hψ0.1, hψ0.2, hf0]

/-- Anisotropic Pauli kinetic density inequality on all of `Space d` when `tsupport ψ ⊆ D`:
`∑_k pauliKineticDensity d (n x) (ψ θ_k • χ_k) x ≤ |∇ψ(x)|² + (1/3) ψ(x)² |∇n(x)|² + ψ(x)² ∑_k |∇θ_k(x)|²`. -/
theorem tsum_pauliKineticDensity_modulatedSpinor_le {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} (hψ_supp : tsupport ψ ⊆ P.D)
    (x : Space d)
    (hdn : x ∈ tsupport ψ → DifferentiableAt ℝ P.n x)
    (hdψ : x ∈ tsupport ψ → DifferentiableAt ℝ ψ x)
    (hdθ : x ∈ tsupport ψ → ∀ k : ι, DifferentiableAt ℝ (P.θ k) x) :
    ∑' k : ι, pauliKineticDensity d (P.n x) (modulatedSpinor P.D P.n P.θ ψ k) x ≤
      gradSq ψ x +
        (1 / 3 : ℝ) * (ψ x) ^ 2 * gradSq P.n x +
        (ψ x) ^ 2 * (∑' k : ι, gradSq (P.θ k) x) := by
  by_cases hx_ts : x ∈ tsupport ψ
  · have hxD : x ∈ P.D := hψ_supp hx_ts
    obtain ⟨U, s, _, hxU, _, hs⟩ := P.local_finset hxD
    have hf_out : ∀ k : ι, k ∉ s →
        pauliKineticDensity d (P.n x) (modulatedSpinor P.D P.n P.θ ψ k) x = 0 ∧
        gradSq (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
      intro k hk
      have hnot := hs k hk x hxU
      have hnhds : (tsupport (P.θ k))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hnot
      have hev : modulatedSpinor P.D P.n P.θ ψ k =ᶠ[𝓝 x] (0 : Space d → Spinor) := by
        filter_upwards [hnhds] with z hz
        have hz0 : P.θ k z = 0 := by
          by_contra hne
          exact hz (subset_closure hne)
        simp [modulatedSpinor, hz0]
      have hfd : fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
        rw [hev.fderiv_eq]
        exact (hasFDerivAt_const (0 : Spinor) x).fderiv
      simp [pauliKineticDensity, pauliTerm, pauliProject_zero_right, gradSq, hfd]
    have hle_grad :
        ∑' k : ι, pauliKineticDensity d (P.n x) (modulatedSpinor P.D P.n P.θ ψ k) x ≤
          ∑' k : ι, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x := by
      have hts1 :
          (∑' k : ι, pauliKineticDensity d (P.n x) (modulatedSpinor P.D P.n P.θ ψ k) x) =
            ∑ k ∈ s, pauliKineticDensity d (P.n x) (modulatedSpinor P.D P.n P.θ ψ k) x :=
        tsum_eq_sum (fun k hk => (hf_out k hk).1)
      have hts2 :
          (∑' k : ι, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x) =
            ∑ k ∈ s, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x :=
        tsum_eq_sum (fun k hk => (hf_out k hk).2)
      rw [hts1, hts2]
      exact Finset.sum_le_sum (fun k _ => pauliKineticDensity_le_gradSq d (P.norm_n x hxD) _ x)
    exact hle_grad.trans (tsum_gradSq_modulatedSpinor_le P hψ_supp x hdn hdψ hdθ)
  · have hψ0 := eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hx_ts
    have hpk0 : ∀ k : ι,
        pauliKineticDensity d (P.n x) (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
      intro k
      have hnot_fk : x ∉ tsupport (modulatedSpinor P.D P.n P.θ ψ k) := by
        intro hmem
        apply hx_ts
        refine closure_mono (fun z hz => ?_) hmem
        intro hψz
        apply hz
        simp [modulatedSpinor, hψz]
      have hev : modulatedSpinor P.D P.n P.θ ψ k =ᶠ[𝓝 x] (0 : Space d → Spinor) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot_fk] with z hz
        by_contra hne
        exact hz (subset_closure hne)
      have hfd : fderiv ℝ (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
        rw [hev.fderiv_eq]
        exact (hasFDerivAt_const (0 : Spinor) x).fderiv
      simp [pauliKineticDensity, pauliTerm, pauliProject_zero_right, hfd]
    simp [hψ0.1, hψ0.2, hpk0]

end PartitionOfUnity

end RoundDrop.SpinFrame
