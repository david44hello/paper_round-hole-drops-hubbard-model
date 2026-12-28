-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityAnalysis

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

abbrev Scalar (d : Dim) := Lp ℂ 2 (volume : Measure (Space d))

variable {d : Dim}

def tone (x ξ : Space d) : ℂ := Complex.exp (↑(-2 * Real.pi * ⟪x,ξ⟫_ℝ) * Complex.I)

lemma tone_norm (x ξ : Space d) : ‖tone x ξ‖ = 1 := by rw [tone,Complex.norm_exp_ofReal_mul_I]

lemma tone_add (x y ξ : Space d) : tone (x+y) ξ = tone x ξ * tone y ξ := by
  simp only [tone,inner_add_left,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma tone_cont (x : Space d) : Continuous (tone x) := by unfold tone; fun_prop

lemma mod_mem (f : Scalar d) (x : Space d) :
    MemLp (fun ξ => tone x ξ * f ξ) 2 volume := by
  refine (Lp.memLp f).mono ((tone_cont x).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  exact Eventually.of_forall fun ξ => by simp only [norm_mul,tone_norm,one_mul,le_refl]

def modulate (x : Space d) (f : Scalar d) := (mod_mem f x).toLp _

lemma mod_ae (x : Space d) (f : Scalar d) :
    ⇑(modulate x f) =ᵐ[volume] fun ξ => tone x ξ * f ξ := (mod_mem f x).coeFn_toLp

lemma spin_mem (f : Scalar d) (z : Spinor) : MemLp (fun ξ => f ξ • z) 2 volume :=
  (Lp.memLp f).smul (memLp_top_const z)

def row (z : Spinor) (x : Space d) : Scalar d →ₗ[ℂ] Wave d where
  toFun f := (spin_mem (modulate x f) z).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(spin_mem (modulate x (f+g)) z).coeFn_toLp,
      Lp.coeFn_add ((spin_mem (modulate x f) z).toLp _) ((spin_mem (modulate x g) z).toLp _),
      (spin_mem (modulate x f) z).coeFn_toLp,(spin_mem (modulate x g) z).coeFn_toLp,
      mod_ae x (f+g),mod_ae x f,mod_ae x g,Lp.coeFn_add f g] with ξ h h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h,h₁,Pi.add_apply,h₂,h₃,h₄,h₅,h₆,h₇,Pi.add_apply,mul_add,add_smul]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(spin_mem (modulate x (c • f)) z).coeFn_toLp,
      Lp.coeFn_smul c ((spin_mem (modulate x f) z).toLp _),
      (spin_mem (modulate x f) z).coeFn_toLp,
      mod_ae x (c • f),mod_ae x f,Lp.coeFn_smul c f] with ξ h h₁ h₂ h₃ h₄ h₅
    simp only [RingHom.id_apply,h,h₁,Pi.smul_apply,h₂,h₃,h₄,h₅,smul_eq_mul,smul_smul]
    rw [mul_left_comm]

lemma row_ae (z : Spinor) (x : Space d) (f : Scalar d) :
    ⇑(row z x f) =ᵐ[volume] fun ξ => (tone x ξ * f ξ) • z := by
  filter_upwards [(spin_mem (modulate x f) z).coeFn_toLp,mod_ae x f] with ξ h h'
  exact h.trans (by rw [h'])

lemma row_norm (z : Spinor) (hz : ‖z‖ = 1) (x : Space d) (f : Scalar d) :
    ‖row z x f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),wave_norm (row_ae z x f)]
  have he : (Lp.memLp f).toLp (⇑f) = f := Lp.ext (Lp.memLp f).coeFn_toLp
  simpa only [norm_smul,norm_mul,tone_norm,one_mul,hz,mul_one,he] using
    (WeakFourier.norm_toLp_sq (Lp.memLp f)).symm

lemma row_shift (z : Spinor) (x y : Space d) (f : Scalar d) :
    row z x (modulate y f) = row z (x+y) f := by
  apply Lp.ext
  filter_upwards [row_ae z x (modulate y f),mod_ae y f,row_ae z (x+y) f] with ξ h h' he
  rw [h,he,h',tone_add,mul_assoc]

def testProduct (v : Wave d) (z : Spinor) (f : Scalar d) (ξ : Space d) :=
  ⟪v ξ, f ξ • z⟫_ℂ

lemma testProduct_int (v : Wave d) (z : Spinor) (f : Scalar d) :
    Integrable (testProduct v z f) volume := Ortho.pairing (Lp.memLp v) (spin_mem f z)

lemma row_inner (v : Wave d) (z : Spinor) (f : Scalar d) (x : Space d) :
    ⟪v,row z x f⟫_ℂ = 𝓕 (testProduct v z f) x := by
  rw [L2.inner_def,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [row_ae z x f] with ξ he
  rw [he,mul_smul,inner_smul_right,real_inner_comm x ξ]
  rfl

lemma row_cont (z : Spinor) (hz : ‖z‖ = 1) (f : Scalar d) :
    Continuous (fun x => row z x f) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hi : Continuous (fun y => ⟪row z x f,row z y f⟫_ℂ) := by
    simp_rw [row_inner]
    exact VectorFourier.fourierIntegral_continuous (L := innerₗ (Space d))
      Real.continuous_fourierChar continuous_inner (testProduct_int _ _ _)
  have hc : Continuous (fun y => ‖row z x f - row z y f‖^2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),row_norm z hz,RCLike.re_to_complex]
    fun_prop
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (hc.tendsto x).sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    Real.sqrt_zero,norm_sub_rev (row z x f)] using ht

end Rigidity
end RoundDrop
