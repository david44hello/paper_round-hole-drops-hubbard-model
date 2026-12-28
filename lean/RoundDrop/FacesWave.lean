-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesWeak
public import RoundDrop.FacesSea

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces.Packets
open Set
open scoped Classical

open SpinFrame

variable {d : Dim} {ψ : Space d → ℝ} {z : Spinor}

/-- Cycle frequency converted to physical momentum. -/
def frequency (ξ : Space d) := (2 * Real.pi) • ξ

def plane (z : Spinor) (p x : Space d) :=
  Complex.exp ((⟪p,x⟫_ℝ : ℂ) * Complex.I) • z

def mode (ψ : Space d → ℝ) (z : Spinor) (x ξ : Space d) :=
  ψ x • plane z (frequency ξ) x

def slope (ψ : Space d → ℝ) (z : Spinor) (a : Fin d.toNat) (x ξ : Space d) :=
  ((fderiv ℝ ψ x (axis (d := d) a) : ℂ) +
    ((ψ x * frequency ξ a : ℝ) : ℂ) * Complex.I) • plane z (frequency ξ) x

lemma plane_norm (z : Spinor) (p x : Space d) : ‖plane z p x‖ = ‖z‖ := by
  rw [plane,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]

lemma mode_packet (c : Layer d) (x ξ : Space d) :
    mode c.ψ (baseSpinor c.p) x ξ = packet c ξ x := by
  unfold mode plane packet frequency
  rw [smul_comm,real_inner_smul_left,real_inner_comm,Real.fourierChar_apply,
    Complex.star_def,← Complex.exp_conj]
  simp [mul_neg, map_ofNat]

lemma plane_smooth (z : Spinor) (p : Space d) : ContDiff ℝ ∞ (plane z p) := by
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)).mul
    contDiff_const).cexp).smul contDiff_const

lemma plane_deriv (z : Spinor) (p x : Space d) (a : Fin d.toNat) :
    fderiv ℝ (plane z p) x (axis (d := d) a) =
      ((p a : ℂ) * Complex.I) • plane z p x := by
  let w := axis (d := d) a
  let l (t : ℝ) := x + t • w
  have hs : HasDerivAt (fun t => ⟪p,l t⟫_ℝ) (p a) 0 := by
    have he : (fun t => ⟪p,l t⟫_ℝ) = (fun t : ℝ => ⟪p,x⟫_ℝ + t * p a) := by
      ext t
      simp [l,w,inner_add_right,real_inner_smul_right,axis,EuclideanSpace.inner_single_right]
    rw [he]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (p a)).const_add ⟪p,x⟫_ℝ
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hs).mul_const Complex.I).cexp
  have hp : HasDerivAt (fun t => plane z p (l t))
      (fderiv ℝ (plane z p) x w) 0 :=
    ((plane_smooth z p).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt w
  have h := hp.unique (he.smul_const z)
  rw [h]
  simp only [plane,l,Function.comp_apply,zero_smul,add_zero,Complex.ofRealCLM_apply,smul_smul]
  rw [mul_comm]

lemma slope_rule (ψ : Space d → ℝ) (z : Spinor) (a : Fin d.toNat) (x ξ : Space d) :
    slope ψ z a x ξ = fderiv ℝ ψ x (axis (d := d) a) • plane z (frequency ξ) x +
      ψ x • fderiv ℝ (plane z (frequency ξ)) x (axis (d := d) a) := by
  rw [slope,plane_deriv,add_smul]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,
    smul_smul,Complex.ofReal_mul,mul_assoc]

lemma slope_sq (hz : ‖z‖ = 1) (a : Fin d.toNat) (x ξ : Space d) :
    ‖slope ψ z a x ξ‖ ^ 2 = (fderiv ℝ ψ x (axis (d := d) a))^2 +
      ψ x ^ 2 * (frequency ξ a)^2 := by
  rw [slope,norm_smul,plane_norm,hz,mul_one,← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,pow_two]
  ring

lemma partial_sq (ψ : Space d → ℝ) (x : Space d) :
    (∑ a, (fderiv ℝ ψ x (axis (d := d) a))^2) = ‖fderiv ℝ ψ x‖^2 := by
  let B := EuclideanSpace.basisFun (Fin d.toNat) ℝ
  have h := B.sum_sq_inner_left (gradient ψ x)
  simp only [inner_gradient_left,B,EuclideanSpace.basisFun_apply] at h
  simpa only [gradient, LinearIsometryEquiv.norm_map,axis] using h

lemma slope_total (hz : ‖z‖ = 1) (x ξ : Space d) :
    (∑ a, ‖slope ψ z a x ξ‖^2) = ‖fderiv ℝ ψ x‖^2 + ψ x ^ 2 * OptimalBalls.kin ξ := by
  simp_rw [slope_sq hz,Finset.sum_add_distrib,← Finset.mul_sum,partial_sq]
  have he : ∑ a, (frequency ξ a)^2 = OptimalBalls.kin ξ := by
    rw [← EuclideanSpace.real_norm_sq_eq,frequency,norm_smul,Real.norm_of_nonneg (by positivity)]
    rfl
  rw [he]

end Faces.Packets
end RoundDrop
