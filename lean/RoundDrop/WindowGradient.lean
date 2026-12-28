-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowSections

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open scoped FourierTransform
open HubbardSurface.Sec1 HubbardRegion.Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j} {p : Direction} {B : Set (Space d)}
  {f u : Space d → Spinor} {g w : Fin d.toNat → Space d → Spinor} {η : ℝ}

def bandMass (x : Wave d) := ∫ ξ in band d (kappaConst d), ‖(𝓕 x : Wave d) ξ‖^2

lemma wave_int (x : Wave d) : Integrable (fun s => ‖x s‖^2) volume :=
  (Lp.memLp _).integrable_norm_pow (p := 2) (by decide)

lemma bandMass_smul (x : Wave d) (z : ℂ) : bandMass (z • x) = ‖z‖^2 * bandMass x := by
  have he : 𝓕 (z • x) = z • 𝓕 x := map_smul (Lp.fourierTransformₗᵢ (Space d) Spinor) z x
  rw [bandMass,bandMass,he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul z (𝓕 x))] with s hs
  rw [hs,Pi.smul_apply,norm_smul,mul_pow]

lemma band_axis {ξ : Space d} (hξ : ξ ∈ band d (kappaConst d)) (a : Fin d.toNat) :
    (2 * Real.pi * ξ a)^2 ≤ kappaConst d := by
  have ha := (PiLp.norm_apply_le (momentum ξ) a).trans ((band_mem ξ).mp hξ).le
  rw [momentum,PiLp.smul_apply,smul_eq_mul,Real.norm_eq_abs] at ha
  simpa only [sq_abs,Real.sq_sqrt (kappaConst_pos d).le] using pow_le_pow_left₀ (abs_nonneg _) ha 2

lemma sea_grad_le (hp : ‖p‖ = 1) (a : Fin d.toNat) (v : Wave d) :
    seaGradForm p a v ≤ kappaConst d * bandMass v := by
  rw [bandMass,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (((wave_int (𝓕 v)).const_mul (kappaConst d)).integrableOn) ?_
  · exact Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  filter_upwards [ae_restrict_mem (band_measurable d (kappaConst d))] with ξ hξ
  exact mul_le_mul (band_axis hξ a) (spin_le hp v ξ) (sq_nonneg _) (kappaConst_pos d).le

def gradWave (hf : Competitor (whole d) F) (a : Fin d.toNat) (i : Fin j) : Wave d :=
  ((hf.1.1 i).2 a).1.toLp _

lemma grad_eq (hf : Competitor (whole d) F) (a : Fin d.toNat) (x : Wave d) :
    (pureState F).gradForm a x = ‖coeff (gradWave hf a) x‖ ^ 2 := by
  unfold Orbitals.gradForm
  rw [pure_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pure_grad]
  have hi : ⟪gradWave hf a i,x⟫_ℂ = ∫ s, ⟪F.grad i a s,x s⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    have ht : ⇑(gradWave hf a i) =ᵐ[volume] F.grad i a := ((hf.1.1 i).2 a).1.coeFn_toLp
    filter_upwards [ht] with s hs
    rw [hs]
  rw [← hi]
  rfl

lemma grad_test_unit (hf : Competitor (whole d) F) (hp : ‖p‖ = 1)
    (hl : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) η)
    (a : Fin d.toNat) {v : Wave d} (hn : ‖v‖ = 1) (hs : ∀ᵐ s ∂volume, s ∉ B → v s = 0) :
    ‖coeff (gradWave hf a) v‖^2 ≤ kappaConst d * bandMass v + η := by
  obtain ⟨t,b,ht,hq,hb⟩ := hl
  have h₀ := hq 1 (fun _ => v) (orthonormal_subsingleton_iff.mpr fun _ => hn) (fun _ => hs)
  rw [Fin.sum_univ_one] at h₀
  have hb' (i) := hb i 1 (fun _ => v) (orthonormal_subsingleton_iff.mpr fun _ => hn) (fun _ => hs)
  simp only [Fin.sum_univ_one] at hb'
  have he := Finset.single_le_sum (f := b) (fun i _ => (abs_nonneg _).trans (hb' i))
    (Finset.mem_univ a)
  rw [← grad_eq hf]
  linarith only [(abs_nonneg _).trans h₀,he,ht,(abs_le.mp (hb' a)).2,sea_grad_le hp a v]

/-- Derivative test on a single occupied linear combination. -/
lemma grad_test (hf : Competitor (whole d) F) (hp : ‖p‖ = 1)
    (hl : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) η)
    (a : Fin d.toNat) (v : Wave d) (hs : ∀ᵐ s ∂volume, s ∉ B → v s = 0)
    {c : Coeff j} (hc : ‖c‖ ≤ 1) :
    ‖⟪synth (gradWave hf a) c,v⟫_ℂ‖^2 ≤ kappaConst d * bandMass v + η * ‖v‖^2 := by
  have hh : ⟪synth (gradWave hf a) c,v⟫_ℂ = ⟪c,coeff (gradWave hf a) v⟫_ℂ := by
    change ⟪∑ i, c i • gradWave hf a i,v⟫_ℂ = _
    rw [sum_inner,PiLp.inner_apply]
    simp [coeff,inner_smul_left,RCLike.inner_apply,mul_comm]
  rw [hh]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hc)) 2).trans ?_
  by_cases hz : v = 0
  · rw [hz,map_zero,norm_zero,show bandMass (0 : Wave d) = 0 by
      simpa using bandMass_smul (0 : Wave d) 0]
    simp
  let z : ℂ := (‖v‖ : ℂ)⁻¹
  have hn : ‖z • v‖ = 1 := by simp [z,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hs' : ∀ᵐ s ∂volume, s ∉ B → (z • v) s = 0 := by
    filter_upwards [hs,Lp.coeFn_smul z v] with s h₁ h₂
    intro h
    simp [h₂,h₁ h]
  have ht := grad_test_unit hf hp hl a hn hs'
  rw [map_smul,norm_smul,mul_pow,bandMass_smul] at ht
  have hm := congrArg (fun r : ℝ => r^2) hn
  simp only [norm_smul,mul_pow,one_pow] at hm
  have hp' : 0 < ‖z‖^2 := by
    have : z ≠ 0 := by simp [z,hz]
    positivity
  apply le_of_mul_le_mul_left _ hp'
  linarith only [ht,congrArg (fun r => η*r) hm]

end RoundDrop.SpectralWindow
