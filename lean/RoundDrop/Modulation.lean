-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import OptimalBalls.Defs

@[expose] public section
noncomputable section
namespace RoundDrop.Modulation

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev H := EuclideanSpace ℂ (Fin 2)
abbrev W (d : ℕ) := Lp H 2 (volume : Measure (E d))

private lemma memLp_mod {d : ℕ} (q : E d) {f : E d → H}
    (hf : MemLp f 2 (volume : Measure (E d))) :
    MemLp (fun x => Real.fourierChar (-⟪x, q⟫_ℝ) • f x) 2 (volume : Measure (E d)) := by
  have hinner : Continuous (fun x : E d => ⟪x, q⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hcont : Continuous (fun x : E d => Real.fourierChar (-⟪x, q⟫_ℝ)) :=
    Real.continuous_fourierChar.comp hinner.neg
  exact hf.of_le (hcont.aestronglyMeasurable.fun_smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => (Circle.norm_smul _ _).le)

private def modLp {d : ℕ} (q : E d) (v : W d) : W d :=
  MemLp.toLp (fun x => Real.fourierChar (-⟪x, q⟫_ℝ) • v x) (memLp_mod q (Lp.memLp v))

private lemma coeFn_modLp {d : ℕ} (q : E d) (v : W d) :
    (modLp q v : E d → H) =ᵐ[volume] fun x => Real.fourierChar (-⟪x, q⟫_ℝ) • v x :=
  MemLp.coeFn_toLp (memLp_mod q (Lp.memLp v))

private lemma isometry_modLp {d : ℕ} (q : E d) : Isometry (modLp q) := by
  intro u v
  dsimp only [modLp]
  rw [Lp.edist_toLp_toLp, Lp.edist_def]
  refine eLpNorm_congr_norm_ae
    ((memLp_mod q (Lp.memLp u)).aestronglyMeasurable.sub
      (memLp_mod q (Lp.memLp v)).aestronglyMeasurable)
    ((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable v)) ?_
  exact Eventually.of_forall fun x => by
    change ‖Real.fourierChar (-⟪x, q⟫_ℝ) • u x - Real.fourierChar (-⟪x, q⟫_ℝ) • v x‖ = ‖u x - v x‖
    rw [← smul_sub, Circle.norm_smul]

private def shiftLp {d : ℕ} (q : E d) : W d →+ W d :=
  Lp.compMeasurePreserving (· + q) (measurePreserving_add_right (volume : Measure (E d)) q)

private lemma coeFn_shiftLp {d : ℕ} (q : E d) (u : W d) :
    (shiftLp q u : E d → H) =ᵐ[volume] fun ξ => u (ξ + q) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right (volume : Measure (E d)) q)

private lemma isometry_shiftLp {d : ℕ} (q : E d) : Isometry (shiftLp q) :=
  Lp.isometry_compMeasurePreserving (measurePreserving_add_right (volume : Measure (E d)) q)

private lemma hasTemperateGrowth_modChar {d : ℕ} (q : E d) :
    Function.HasTemperateGrowth (fun x : E d => (Real.fourierChar (-⟪x, q⟫_ℝ) : ℂ)) := by
  have hc : Function.HasTemperateGrowth (fun _ : E d => (2 * Real.pi : ℝ)) :=
    Function.HasTemperateGrowth.const (2 * Real.pi)
  have h1 : Function.HasTemperateGrowth (fun x : E d => 2 * Real.pi * (-⟪x, q⟫_ℝ)) :=
    hc.fun_mul (Function.hasTemperateGrowth_inner_left q).fun_neg
  have h2 : Function.HasTemperateGrowth
      ((fun t : ℝ => Complex.exp (↑t * Complex.I)) ∘ fun x : E d => 2 * Real.pi * (-⟪x, q⟫_ℝ)) :=
    Complex.hasTemperateGrowth_exp_mul_I.comp h1
  simpa only [Function.comp_def, Real.fourierChar_apply] using h2

private lemma fourier_modSchwartz {d : ℕ} (q : E d) (φ : SchwartzMap (E d) H) :
    (𝓕 (modLp q (φ.toLp 2 (volume : Measure (E d)))) : W d) =
      shiftLp q (𝓕 (φ.toLp 2 (volume : Measure (E d))) : W d) := by
  let g : E d → ℂ := fun x => (Real.fourierChar (-⟪x, q⟫_ℝ) : ℂ)
  have hg : g.HasTemperateGrowth := hasTemperateGrowth_modChar q
  let ψ : SchwartzMap (E d) H := SchwartzMap.smulLeftCLM H g φ
  have hmod : modLp q (φ.toLp 2 (volume : Measure (E d))) = ψ.toLp 2 (volume : Measure (E d)) := by
    apply Lp.ext
    filter_upwards [coeFn_modLp q (φ.toLp 2 (volume : Measure (E d))),
      φ.coeFn_toLp 2 (volume : Measure (E d)),
      ψ.coeFn_toLp 2 (volume : Measure (E d))] with x h1 h2 h3
    rw [h1, h2, h3]
    dsimp only [ψ]
    rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    dsimp only [g]
    rw [Circle.smul_def]
  have hfψ : (𝓕 (ψ.toLp 2 (volume : Measure (E d))) : W d) =
      (𝓕 ψ).toLp 2 (volume : Measure (E d)) :=
    SchwartzMap.toLp_fourier_eq ψ
  have hfφ : (𝓕 (φ.toLp 2 (volume : Measure (E d))) : W d) =
      (𝓕 φ).toLp 2 (volume : Measure (E d)) :=
    SchwartzMap.toLp_fourier_eq φ
  rw [hmod, hfψ, hfφ]
  apply Lp.ext
  have hqmp : QuasiMeasurePreserving (· + q) (volume : Measure (E d)) (volume : Measure (E d)) :=
    (measurePreserving_add_right (volume : Measure (E d)) q).quasiMeasurePreserving
  filter_upwards [(𝓕 ψ).coeFn_toLp 2 (volume : Measure (E d)),
    coeFn_shiftLp q ((𝓕 φ).toLp 2 (volume : Measure (E d))),
    hqmp.ae_eq_comp ((𝓕 φ).coeFn_toLp 2 (volume : Measure (E d)))] with ξ h1 h2 h3
  have h3' : ((𝓕 φ).toLp 2 (volume : Measure (E d))) (ξ + q) = (𝓕 φ) (ξ + q) := h3
  rw [h1, h2, h3']
  have hψc : (𝓕 ψ) ξ = 𝓕 (ψ : E d → H) ξ := congr_fun (SchwartzMap.fourier_coe ψ) ξ
  have hφc : (𝓕 φ) (ξ + q) = 𝓕 (φ : E d → H) (ξ + q) :=
    congr_fun (SchwartzMap.fourier_coe φ) (ξ + q)
  rw [hψc, hφc, Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [ψ]
  rw [SchwartzMap.smulLeftCLM_apply_apply hg]
  dsimp only [g]
  simp_rw [Circle.smul_def]
  rw [smul_smul, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul, inner_add_right, neg_add]

private lemma fourier_modLp {d : ℕ} (q : E d) (v : W d) :
    (𝓕 (modLp q v) : W d) = shiftLp q (𝓕 v : W d) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ H 2 (volume : Measure (E d))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hF : Continuous (𝓕 : W d → W d) := FourierTransform.continuous_fourier
  have hg : Continuous (fun u : W d => (𝓕 (modLp q u) : W d)) :=
    hF.comp (isometry_modLp q).continuous
  have hh : Continuous (fun u : W d => shiftLp q (𝓕 u : W d)) :=
    (isometry_shiftLp q).continuous.comp hF
  refine congr_fun (hd.equalizer hg hh (funext fun φ => ?_)) v
  simpa only [Function.comp_apply, SchwartzMap.toLpCLM_apply] using fourier_modSchwartz q φ

theorem correlation {d : ℕ} (v w : W d) (q : E d) :
    (∫ x, (Real.fourierChar (⟪x,q⟫_ℝ) : ℂ) * ⟪v x,w x⟫_ℂ) =
      ∫ ξ, ⟪(𝓕 v : W d) (ξ + q),(𝓕 w : W d) ξ⟫_ℂ := by
  calc
    (∫ x, (Real.fourierChar (⟪x, q⟫_ℝ) : ℂ) * ⟪v x, w x⟫_ℂ)
        = ⟪modLp q v, w⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_modLp q v] with x hx
          rw [hx, Circle.smul_def, inner_smul_left, Circle.starRingEnd_addChar, neg_neg]
    _ = ⟪(𝓕 (modLp q v) : W d), (𝓕 w : W d)⟫_ℂ := (Lp.inner_fourier_eq (modLp q v) w).symm
    _ = ⟪shiftLp q (𝓕 v : W d), (𝓕 w : W d)⟫_ℂ := by rw [fourier_modLp]
    _ = ∫ ξ, ⟪(𝓕 v : W d) (ξ + q), (𝓕 w : W d) ξ⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_shiftLp q (𝓕 v : W d)] with ξ hξ
          rw [hξ]

end RoundDrop.Modulation
