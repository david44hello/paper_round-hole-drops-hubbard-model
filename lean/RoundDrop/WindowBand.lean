-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowGradient

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open scoped FourierTransform
open HubbardSurface.Sec1 HubbardRegion.Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j} {p : Direction} {B : Set (Space d)}
  {f u : Space d → Spinor} {g w : Fin d.toNat → Space d → Spinor} {η : ℝ}

lemma two_norm {E : Type} [NormedAddCommGroup E] (x y : E) :
    ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,sq_nonneg (‖x‖-‖y‖)]

lemma band_sub (x y : Wave d) : bandMass (x-y) ≤ 2*bandMass x + 2*‖y‖^2 := by
  have he : 𝓕 (x-y) = 𝓕 x - 𝓕 y := map_sub (Lp.fourierTransformₗᵢ (Space d) Spinor) x y
  let D := band d (kappaConst d)
  have hy : (∫ ξ in D, ‖(𝓕 y : Wave d) ξ‖^2) ≤ ‖y‖^2 := by
    refine (setIntegral_le_integral (wave_int (𝓕 y)) (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
    rw [wave_energy,Lp.norm_fourier_eq]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2)))
  rw [bandMass,bandMass,he,← integral_const_mul,← integral_const_mul,
    ← integral_add ((wave_int (𝓕 x)).integrableOn.const_mul _) ((wave_int (𝓕 y)).integrableOn.const_mul _)]
  apply integral_mono_ae (wave_int _).integrableOn
    (((wave_int _).integrableOn.const_mul _).add ((wave_int _).integrableOn.const_mul _))
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (𝓕 x) (𝓕 y))] with ξ h
  rw [h, Pi.sub_apply,sub_eq_add_neg]
  simpa using two_norm ((𝓕 x : Wave d) ξ) (-((𝓕 y : Wave d) ξ))

lemma band_deriv {x y : Wave d} {v : Space d → Spinor} {a : Fin d.toNat} {R : ℝ}
    (hf : MemLp f 2 volume) (hv : MemLp v 2 volume) (hw : WeakPartial (axis a) f v)
    (hx : ⇑x =ᵐ[volume] f) (hy : ⇑y =ᵐ[volume] v) (hR : ∀ᵐ s ∂volume, R ≤ ‖s‖ → f s = 0) :
    bandMass y ≤ kappaConst d * ‖x‖^2 := by
  have he := symbol hR hw hf hv
  rw [show hf.toLp _ = x from Lp.ext (hf.coeFn_toLp.trans hx.symm),
    show hv.toLp _ = y from Lp.ext (hv.coeFn_toLp.trans hy.symm)] at he
  rw [bandMass,← integral_indicator (band_measurable _ _),← Lp.norm_fourier_eq x,
    ← wave_energy,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((wave_int (𝓕 x)).const_mul _) ?_
  · exact Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  filter_upwards [he] with ξ h
  by_cases hm : ξ ∈ band d (kappaConst d)
  · rw [Set.indicator_of_mem hm,h,norm_neg,norm_smul,mul_pow,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa using band_axis hm a
  · rw [Set.indicator_of_notMem hm]
    exact mul_nonneg (kappaConst_pos d).le (sq_nonneg _)

lemma subtract_h1 (hf : H1 (whole d) f g) (hu : H1 (whole d) u w) :
    H1 (whole d) (f-u) (g-w) := by
  refine ⟨hf.1.sub hu.1,fun a => ⟨(hf.2 a).1.sub (hu.2 a).1,?_⟩⟩
  simpa only [Pi.add_apply,Pi.neg_apply,Function.comp_def,neg_smul,one_smul,sub_eq_add_neg] using
    weak_add (hf.2 a).2 (weak_smul (hu.2 a).2 (-1))

lemma band_control (hf : H1 (whole d) f g) (hu : H1 (whole d) u w)
    {R : ℝ} (hR : ∀ᵐ s ∂volume, R ≤ ‖s‖ → f s - u s = 0)
    (a : Fin d.toNat) {v : Wave d} :
    bandMass v ≤ 2*kappaConst d * (∫ s, ‖f s - u s‖^2) +
      2 * (∫ s, ‖g a s - w a s - v s‖^2) := by
  have h := subtract_h1 hf hu
  let X : Wave d := h.1.toLp _
  let Y : Wave d := (h.2 a).1.toLp _
  have hx : ⇑X =ᵐ[volume] fun s => f s - u s := h.1.coeFn_toLp
  have hy : ⇑Y =ᵐ[volume] fun s => g a s - w a s := (h.2 a).1.coeFn_toLp
  have hb := band_deriv (a := a) h.1 (h.2 a).1 (h.2 a).2 hx hy hR
  have hd := band_sub Y (Y-v)
  rw [sub_sub_cancel,wave_norm (wave_diff hy (v := Y) (w := v) (g := fun s => v s) (by rfl))] at hd
  rw [wave_norm hx] at hb
  linarith only [hd,hb]

lemma grad_small (hf : Competitor (whole d) F) (hp : ‖p‖ = 1)
    (hl : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) η)
    (a : Fin d.toNat) {c : Coeff j} (hc : ‖c‖ ≤ 1)
    {V : Wave d} (hv : ∀ᵐ s ∂volume, s ∉ B → V s = 0)
    {ψ : Space d → ℝ} (hψ : ∀ s, ψ s ∈ Set.Icc (0:ℝ) 1)
    (hV : ⇑V =ᵐ[volume] fun s => ψ s • (synth (gradWave hf a) c) s) :
    ‖V‖^2 ≤ η + Real.sqrt (kappaConst d * bandMass V) := by
  let G := synth (gradWave hf a) c
  have ht := grad_test hf hp hl a V hv hc
  have hle : ‖V‖^2 ≤ ‖⟪G,V⟫_ℂ‖ := by
    rw [← wave_energy,MeasureTheory.L2.inner_def]
    refine le_trans ?_ (Complex.re_le_norm _)
    have hi := integral_re (pairing (Lp.memLp G) (Lp.memLp V))
    rw [RCLike.re_to_complex] at hi
    rw [← hi]
    apply integral_mono_ae (wave_int V) (pairing (Lp.memLp G) (Lp.memLp V)).re
    filter_upwards [hV] with s hs
    change V s = ψ s • G s at hs
    rw [hs,norm_smul, mul_pow,Real.norm_eq_abs,sq_abs,
      RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,← Complex.ofReal_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hψ s).1,(hψ s).2] : ψ s ^ 2 ≤ ψ s) (sq_nonneg _)
  have hsq := (pow_le_pow_left₀ (sq_nonneg _) hle 2).trans ht
  have hn : 0 ≤ kappaConst d * bandMass V :=
    mul_nonneg (kappaConst_pos d).le (integral_nonneg fun _ => sq_nonneg _)
  have hη : 0 ≤ η := by
    obtain ⟨t,b,ht,hq,hb⟩ := hl
    have hz : Orthonormal ℂ (fun _ : Fin 0 => (0 : Wave d)) :=
      orthonormal_subsingleton_iff.mpr fun i => Fin.elim0 i
    have h₁ : 0 ≤ t := by simpa using hq 0 _ hz (fun i => Fin.elim0 i)
    have h₂ (i) : 0 ≤ b i := by simpa using hb i 0 _ hz (fun i => Fin.elim0 i)
    exact (add_nonneg h₁ (Finset.sum_nonneg fun i _ => h₂ i)).trans ht
  by_contra! h
  have h' := mul_lt_mul_of_pos_right (show Real.sqrt (kappaConst d * bandMass V) < ‖V‖^2 - η
    by linarith) (show 0 < ‖V‖^2 by linarith [Real.sqrt_nonneg (kappaConst d * bandMass V)])
  have h'' := mul_le_mul_of_nonneg_left
    (show Real.sqrt (kappaConst d * bandMass V) ≤ ‖V‖^2 by linarith)
    (Real.sqrt_nonneg (kappaConst d * bandMass V))
  linarith only [hsq,h',h'',Real.sq_sqrt hn]

end RoundDrop.SpectralWindow
