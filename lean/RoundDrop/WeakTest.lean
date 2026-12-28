-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Regular

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
variable {d : Dim} {f g : Space d → Spinor} {v : Space d}

lemma complex_smul_split (z : ℂ) (u : Spinor) :
    z • u = z.re • u + Complex.I • (z.im • u) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal, smul_smul, ← add_smul,
    mul_comm Complex.I, Complex.re_add_im]

/-- Weak integration by parts against a complex-valued compact test. -/
lemma complex_test (hw : WeakPartial v f g) {ψ : Space d → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, ψ x • g x) = -(∫ x, fderiv ℝ ψ x v • f x) := by
  let a := Complex.reCLM ∘ ψ
  let b := Complex.imCLM ∘ ψ
  have ha : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp hψ
  have hb : ContDiff ℝ ∞ b := Complex.imCLM.contDiff.comp hψ
  have hca : HasCompactSupport a := hc.comp_left rfl
  have hcb : HasCompactSupport b := hc.comp_left rfl
  have hga := hw.2.1.integrable_smul_left_of_hasCompactSupport ha.continuous hca
  have hgb := hw.2.1.integrable_smul_left_of_hasCompactSupport hb.continuous hcb
  have hfa := hw.1.integrable_smul_left_of_hasCompactSupport
    ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (hca.fderiv_apply ℝ v)
  have hfb := hw.1.integrable_smul_left_of_hasCompactSupport
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const) (hcb.fderiv_apply ℝ v)
  have h1 (x) : ψ x • g x = a x • g x + Complex.I • (b x • g x) :=
    complex_smul_split _ _
  have h2 (x) : fderiv ℝ ψ x v • f x =
      fderiv ℝ a x v • f x + Complex.I • (fderiv ℝ b x v • f x) := by
    have hd := (hψ.differentiable (by simp) x).hasFDerivAt
    have hl : fderiv ℝ a x v = (fderiv ℝ ψ x v).re :=
      congrArg (fun L => L v) (Complex.reCLM.hasFDerivAt.comp x hd).fderiv
    have hr : fderiv ℝ b x v = (fderiv ℝ ψ x v).im :=
      congrArg (fun L => L v) (Complex.imCLM.hasFDerivAt.comp x hd).fderiv
    rw [hl,hr]
    exact complex_smul_split _ _
  simp_rw [h1,h2]
  rw [integral_add (g := fun x => Complex.I • b x • g x) hga (hgb.smul Complex.I),
    integral_add (g := fun x => Complex.I • (fderiv ℝ b x v) • f x) hfa (hfb.smul Complex.I),
    integral_smul,integral_smul,hw.2.2 a ha hca,hw.2.2 b hb hcb,smul_neg, neg_add]

def character (ξ x : Space d) := Complex.exp ((↑(-2 * Real.pi * ⟪x,ξ⟫_ℝ) : ℂ) * Complex.I)

lemma character_smooth (ξ : Space d) : ContDiff ℝ ∞ (character ξ) := by
  exact ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).mul contDiff_const).cexp

lemma character_derivative (ξ x : Space d) (a : Fin d.toNat) :
    fderiv ℝ (character ξ) x (axis a) =
      character ξ x * (↑(-2 * Real.pi * ξ a : ℝ) * Complex.I) := by
  let l : ℝ → Space d := fun t => x + t • axis a
  have hd : HasDerivAt (fun t => character ξ (l t)) (fderiv ℝ (character ξ) x (axis a)) 0 :=
    ((character_smooth ξ).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _
  have hi : HasDerivAt (fun t => ⟪l t,ξ⟫_ℝ) (ξ a) 0 := by
    have h : (fun t => ⟪l t,ξ⟫_ℝ) = fun t => ⟪x,ξ⟫_ℝ + t * ξ a := by
      funext t
      simp [l,axis,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
    rw [h]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (ξ a)).const_add (⟪x,ξ⟫_ℝ)
  have hr := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (hi.const_mul (-2*Real.pi))).mul_const Complex.I).cexp
  simpa [l, character, Function.comp_def] using hd.unique hr

end RoundDrop
