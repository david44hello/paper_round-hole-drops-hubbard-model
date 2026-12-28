-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Match

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open OptimalBalls (kin)
namespace LocalizationProof

variable {d : Dim} {v V : Space d → Spinor} {f : Space d → ℝ}

def axisEnergy (a : Fin d.toNat) (q ξ : Space d) : ℝ :=
  ((2 * Real.pi * (ξ + q) a)^2 + (2 * Real.pi * ξ a)^2) / 2

lemma axis_sum (q ξ : Space d) :
    (∑ a, axisEnergy a q ξ) = (kin (ξ+q) + kin ξ)/2 := by
  simp only [axisEnergy,← Finset.sum_div,Finset.sum_add_distrib,mul_pow,← Finset.mul_sum,
    kin,EuclideanSpace.real_norm_sq_eq]

lemma cross_algebra (a : Fin d.toNat) (q ξ : Space d) (v w : Spinor) :
    ⟪coeff (ξ+q) a • v,coeff ξ a • w⟫_ℂ + (1/2 : ℂ) *
      (coeff q a * ⟪v,coeff ξ a • w⟫_ℂ + coeff q a * ⟪coeff (ξ+q) a • v,w⟫_ℂ) =
        (axisEnergy a q ξ : ℂ) * ⟪v,w⟫_ℂ := by
  simp only [inner_smul_left, inner_smul_right,coeff,axisEnergy,PiLp.add_apply,
    map_mul,Complex.conj_ofReal,Complex.conj_I]
  generalize ⟪v,w⟫_ℂ = z
  apply Complex.ext <;> simp [sq] <;> ring

lemma cross_real (v w : Spinor) (b a : ℝ) :
    (b:ℂ) * ⟪w,w⟫_ℂ + (1/2 : ℂ) * ((a:ℂ) * ⟪v,w⟫_ℂ + (a:ℂ) * ⟪w,v⟫_ℂ) =
      ((b * ‖w‖^2 + a * (⟪v,w⟫_ℂ).re : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K,← inner_conj_symm w v]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  generalize ⟪v,w⟫_ℂ = z
  apply Complex.ext <;> simp [sq] <;> ring

def jet (v : Space d → Spinor) (g : Fin d.toNat → Space d → Spinor)
    (f : Space d → ℝ) (x : Space d) :=
  ∑ a, (f x * ‖g a x‖^2 + dAxis a f x * (⟪v x,g a x⟫_ℂ).re)

lemma jet_match (hf : SmoothTest f) (hv : Transforms v V)
    {g : Fin d.toNat → Space d → Spinor} (hg : ∀ a, Transforms (g a) (fun ξ => coeff ξ a • V ξ)) :
    Match f (fun x => (jet v g f x : ℂ)) (fun q ξ =>
      (↑((kin (ξ+q) + kin ξ)/2 : ℝ) : ℂ) * ⟪V (ξ+q),V ξ⟫_ℂ) := by
  have h (a : Fin d.toNat) := (pairing_match hf (hg a) (hg a)).add
    (((derivative_match hf hv (hg a) a).add (derivative_match hf (hg a) hv a)).mul (1/2))
  have ht := Match.sum (S := Finset.univ) (fun a _ => h a)
  refine ht.congr (fun x => ?_) (fun q ξ => ?_)
  · simp only [jet,Complex.ofReal_sum,cross_real]
  · simp only [cross_algebra,← Finset.sum_mul,← Complex.ofReal_sum,axis_sum]

lemma square_match (hf : SmoothTest f) {g : Space d → ℝ}
    {w : Space d → Spinor} (hw : Transforms w (fun ξ => g ξ • V ξ)) :
    Match f (fun x => (↑(f x * ‖w x‖^2 : ℝ) : ℂ)) (fun q ξ =>
      (↑(g (ξ+q) * g ξ : ℝ) : ℂ) * ⟪V (ξ+q),V ξ⟫_ℂ) := by
  refine (pairing_match hf hw hw).congr (fun x => ?_) (fun q ξ => ?_)
  · simp [inner_self_eq_norm_sq_to_K]
  · simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.ofReal_mul,mul_assoc]
    rw [mul_left_comm]

end LocalizationProof

end RoundDrop
