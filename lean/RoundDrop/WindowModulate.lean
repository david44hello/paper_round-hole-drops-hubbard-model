-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowMoments

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}

def osc (q : Space d) := character ((-1/(2*Real.pi)) • q)
def mode (q : Space d) (f : Space d → Spinor) (s : Space d) := osc q s • f s
def modeGrad (q : Space d) (f : Space d → Spinor) (g : Fin d.toNat → Space d → Spinor)
    (a : Fin d.toNat) (s : Space d) := mode q (g a) s + phaseRate q a • mode q f s

lemma osc_norm (q s : Space d) : ‖osc q s‖ = 1 := by simp [osc,character,Complex.norm_exp]

lemma mode_norm (q : Space d) (f : Space d → Spinor) (s : Space d) :
    ‖mode q f s‖ = ‖f s‖ := by rw [mode,norm_smul,osc_norm,one_mul]

lemma pol_mode (p : Direction) (q : Space d) (s : Space d) :
    ‖pauliProject p (mode q f s)‖ = ‖pauliProject p (f s)‖ := by
  change ‖pol p (osc q s • f s)‖ = ‖pol p (f s)‖
  rw [map_smul,norm_smul,osc_norm,one_mul]

lemma osc_diff (q : Space d) : ContDiff ℝ ∞ (osc q) := character_smooth _

lemma osc_deriv (q s : Space d) (a : Fin d.toNat) :
    fderiv ℝ (osc q) s (axis a) = osc q s * phaseRate q a := by
  rw [osc, character_derivative,phaseRate]
  have he : -2 * Real.pi * (((-1/(2*Real.pi)) • q : Space d) a) = q a := by
    rw [PiLp.smul_apply,smul_eq_mul]
    field_simp
  rw [he]

lemma mode_lp (q : Space d) (hf : MemLp f 2 volume) : MemLp (mode q f) 2 volume :=
  hf.mono ((osc_diff q).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun s => (mode_norm q f s).le)

/-- Multiplication by a plane wave preserves the weak H¹ domain. -/
lemma mode_h1 (q : Space d) (hf : H1 (whole d) f g) :
    H1 (whole d) (mode q f) (modeGrad q f g) := by
  have hu := mode_lp q hf.1
  refine ⟨hu, fun a => ?_⟩
  have h₁ := mode_lp q (hf.2 a).1
  have h₂ := hu.const_smul (phaseRate q a)
  have hw : WeakPartial (axis a) f (g a) := (hf.2 a).2
  refine ⟨h₁.add h₂,hu.locallyIntegrable one_le_two,(h₁.add h₂).locallyIntegrable one_le_two,?_⟩
  intro φ hφ hc
  let ψ (s : Space d) := (φ s : ℂ) * osc q s
  have hψ : ContDiff ℝ ∞ ψ := (Complex.ofRealCLM.contDiff.comp hφ).mul (osc_diff q)
  have hψ' : HasCompactSupport ψ := (hc.comp_left Complex.ofReal_zero).mul_right
  have ht := complex_test hw hψ hψ'
  have hd (s : Space d) : fderiv ℝ ψ s (axis a) • f s =
      φ s • (phaseRate q a • mode q f s) + fderiv ℝ φ s (axis a) • mode q f s := by
    have hdc : fderiv ℝ (fun s => (φ s : ℂ)) s (axis a) = (fderiv ℝ φ s (axis a) : ℂ) :=
      congrArg (fun L => L (axis a))
        (Complex.ofRealCLM.hasFDerivAt.comp s (hφ.differentiable (by simp) s).hasFDerivAt).fderiv
    unfold ψ
    have hp : DifferentiableAt ℝ (fun y => (φ y : ℂ)) s :=
      Complex.ofRealCLM.differentiableAt.comp s (hφ.differentiable (by simp) s)
    rw [fderiv_fun_mul hp ((osc_diff q).differentiable (by simp) s)]
    simp only [add_apply,smul_apply,smul_eq_mul,
      osc_deriv,hdc,mode,add_smul,mul_smul]
    rw [smul_comm (osc q s) (phaseRate q a),smul_comm (osc q s) ((fderiv ℝ φ s (axis a) : ℂ))]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  have hi := (h₁.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hφ.continuous hc
  have hi' := (h₂.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hφ.continuous hc
  have hc' := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis (d := d) a))
  have hi'' := (hu.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hc' (hc.fderiv_apply ℝ (axis a))
  have hv (s : Space d) : ψ s • g a s = φ s • mode q (g a) s := by
    simp only [ψ,mul_smul,mode,RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal]
  simp_rw [hd,hv] at ht
  change (∫ s, φ s • modeGrad q f g a s) =
    -(∫ s, fderiv ℝ φ s (axis a) • mode q f s)
  simp only [modeGrad,smul_add]
  simp only [Pi.smul_apply] at hi'
  rw [integral_add hi' hi''] at ht
  rw [integral_add hi hi',ht]
  abel

lemma mode_ortho {k : ℕ} {u : Fin k → Space d → Spinor}
    (hu : ∀ i, MemLp (u i) 2 volume)
    (ho : Orthonormal ℂ (fun i => (hu i).toLp _)) (q : Space d) :
    Orthonormal ℂ (fun i => (mode_lp q (hu i)).toLp _) := by
  rw [orthonormal_iff_ite]
  intro i l
  rw [← orthonormal_iff_ite.mp ho i l,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hu i).coeFn_toLp,(hu l).coeFn_toLp,(mode_lp q (hu i)).coeFn_toLp,
    (mode_lp q (hu l)).coeFn_toLp] with s hi hl hi' hl'
  rw [hi,hl,hi',hl',mode,mode,inner_smul_left,inner_smul_right,← mul_assoc]
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,osc_norm]
  simp

lemma mode_error (q : Space d) (f : Space d → Spinor)
    (g : Fin d.toNat → Space d → Spinor) (s : Space d) :
    errorAt q (mode q f) (modeGrad q f g) s = ∑ a, ‖g a s‖^2 := by
  simp [errorAt, modeGrad, mode_norm]

end RoundDrop.SpectralWindow
