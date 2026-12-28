-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Extracted and modified from OptimalBalls.LocalDensity (Apache License 2.0).
module

public import OptimalBalls.Local

@[expose] public section
noncomputable section
namespace RoundDrop.Kernel

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open OptimalBalls Set
open scoped FourierTransform

variable {d : ℕ}
private lemma circle_smul_eq_mul (c : Circle) (z : ℂ) : c • z = (c : ℂ) * z := rfl

private lemma norm_circle_coe (c : Circle) : ‖(c : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp c.2
private lemma fourierInv_apply_eq (f : E d → ℂ) (w : E d) :
    𝓕⁻ f w = ∫ v, Real.fourierChar (inner ℝ v w) • f v := by
  first | rfl | simp [FourierTransformInv.fourierInv, FourierTransform.fourier,
    VectorFourier.fourierIntegral]

private lemma measurePreserving_sub_right_vol (y : E d) :
    MeasurePreserving (fun x : E d => x - y) volume volume := by
  have h : (fun x : E d => x - y) = (· + -y) := by
    ext x
    simp [sub_eq_add_neg]
  rw [h]
  exact measurePreserving_add_right volume (-y)

private lemma integral_sub_right_vol (f : E d → ℝ) (y : E d) :
    (∫ x, f (x - y)) = ∫ z, f z := by
  have h : (fun x : E d => f (x - y)) = fun x => f (Homeomorph.addRight (-y) x) := by
    ext x
    simp [sub_eq_add_neg]
  rw [h]
  exact (measurePreserving_add_right volume (-y)).integral_comp
    (Homeomorph.addRight (-y)).measurableEmbedding f

private lemma continuous_kin : Continuous (kin (d := d)) :=
  (continuous_const.mul continuous_norm).pow 2

private lemma continuous_gMinus (θ : ℝ) : Continuous (gMinus (d := d) θ) :=
  Real.continuous_sqrt.comp ((continuous_const.sub continuous_kin).max continuous_const)

private lemma hasCompactSupport_gMinus (θ : ℝ) : HasCompactSupport (gMinus (d := d) θ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E d) (max θ 0 + 1)) ?_
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hle
  have hlt : max θ 0 + 1 < ‖ξ‖ := lt_of_not_ge hle
  have h1 : (1 : ℝ) ≤ ‖ξ‖ := by linarith [le_max_right θ 0]
  have h2 : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [Real.pi_gt_three]
  have hkin : θ ≤ kin ξ := by
    unfold kin
    have h3 : ‖ξ‖ ≤ (2 * Real.pi * ‖ξ‖) ^ 2 := by nlinarith
    linarith [le_max_left θ 0]
  have hzero : gMinus θ ξ = 0 := by
    unfold gMinus
    rw [max_eq_right (sub_nonpos.mpr hkin), Real.sqrt_zero]
  exact hξ hzero

private lemma integrable_gMinus (θ : ℝ) : Integrable (gMinus (d := d) θ) :=
  (continuous_gMinus θ).integrable_of_hasCompactSupport (hasCompactSupport_gMinus θ)

private lemma memLp_two_of_continuous_hasCompactSupport {f : E d → ℂ}
    (hf : Continuous f) (hcf : HasCompactSupport f) : MemLp f 2 := by
  have hcont : Continuous (fun x => ‖f x‖ ^ 2) := hf.norm.pow 2
  have hsupp : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hcf fun x hx =>
      subset_tsupport f fun h0 => hx (by simp [h0])
  have hint : Integrable (fun x => ‖f x‖ ^ 2) :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hmeas : AEStronglyMeasurable f := hf.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 hint

private lemma gMinus_ofReal_integrable (θ : ℝ) :
    Integrable (fun ξ : E d => (gMinus θ ξ : ℂ)) :=
  (Complex.continuous_ofReal.comp (continuous_gMinus θ)).integrable_of_hasCompactSupport
    ((hasCompactSupport_gMinus θ).comp_left Complex.ofReal_zero)

private lemma gMinus_ofReal_memLp (θ : ℝ) :
    MemLp (fun ξ : E d => (gMinus θ ξ : ℂ)) 2 :=
  memLp_two_of_continuous_hasCompactSupport
    (Complex.continuous_ofReal.comp (continuous_gMinus θ))
    ((hasCompactSupport_gMinus θ).comp_left Complex.ofReal_zero)

private lemma continuous_fourierInv_of_integrable {f : E d → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) := by
  have hEq : 𝓕⁻ f = fun w => ∫ v, ((Real.fourierChar (inner ℝ v w) : Circle) : ℂ) * f v := by
    ext w
    rw [fourierInv_apply_eq]
    simp_rw [circle_smul_eq_mul]
  rw [hEq]
  refine continuous_of_dominated (bound := fun v => ‖f v‖) ?_ ?_ hf.norm ?_
  · intro w
    have hcont : Continuous fun v : E d => ((Real.fourierChar (inner ℝ v w) : Circle) : ℂ) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro w
    filter_upwards with v
    rw [norm_mul, norm_circle_coe, one_mul]
  · filter_upwards with v
    exact (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))).mul continuous_const
theorem seaTerm_spec {Ω : Set (E d)} (hvol : volume Ω ≠ ⊤) (θ : ℝ) :
    Integrable (fun x => ∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2) ∧
    ∫ x, ∫ y in Ω, ‖𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ)) (x - y)‖ ^ 2 =
      seaEnergy d θ * volume.real Ω := by
  let gHat : E d → ℂ := 𝓕⁻ (fun ξ : E d => (gMinus θ ξ : ℂ))
  have hgHat_cont : Continuous gHat :=
    continuous_fourierInv_of_integrable (gMinus_ofReal_integrable (d := d) θ)
  have hpl := plancherel_inv (gMinus_ofReal_integrable (d := d) θ) (gMinus_ofReal_memLp (d := d) θ)
  have hgHat_sq_int : Integrable (fun z => ‖gHat z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hpl.1.aestronglyMeasurable).1 hpl.1
  have hgHat_sq_eq : (∫ z, ‖gHat z‖ ^ 2) = seaEnergy d θ := by
    rw [hpl.2]
    unfold seaEnergy
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold gMinus
    exact Real.sq_sqrt (le_max_right _ _)
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hvol⟩
  let F : E d → E d → ℝ := fun x y => ‖gHat (x - y)‖ ^ 2
  have hF_cont : Continuous (Function.uncurry F) :=
    (hgHat_cont.comp (continuous_fst.sub continuous_snd)).norm.pow 2
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict Ω)) := by
    rw [integrable_prod_iff' hF_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y =>
      memLp_one_iff_integrable.1
        ((memLp_one_iff_integrable.2 hgHat_sq_int).comp_measurePreserving
          (measurePreserving_sub_right_vol y)), ?_⟩
    have hconst : (fun y : E d => ∫ x, ‖Function.uncurry F (x, y)‖) = fun _ => seaEnergy d θ := by
      ext y
      have hnorm : (fun x => ‖‖gHat (x - y)‖ ^ 2‖) = fun x => ‖gHat (x - y)‖ ^ 2 := by
        ext x
        exact Real.norm_of_nonneg (sq_nonneg _)
      change (∫ x, ‖‖gHat (x - y)‖ ^ 2‖) = _
      rw [hnorm, integral_sub_right_vol (fun z => ‖gHat z‖ ^ 2) y, hgHat_sq_eq]
    rw [hconst]
    exact integrable_const (seaEnergy d θ)
  refine ⟨hF_int.integral_prod_left, ?_⟩
  change ∫ x, ∫ y in Ω, F x y = _
  rw [integral_integral_swap hF_int]
  have hinner : (fun y : E d => ∫ x, F x y) = fun _ => seaEnergy d θ := by
    ext y
    change (∫ x, ‖gHat (x - y)‖ ^ 2) = _
    rw [integral_sub_right_vol (fun z => ‖gHat z‖ ^ 2) y, hgHat_sq_eq]
  rw [hinner, setIntegral_const, smul_eq_mul, mul_comm]

end RoundDrop.Kernel
