-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Family
public import RoundDrop.Modulation
import all OptimalBalls.LocalError

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open OptimalBalls (testFunctions)
namespace LocalizationProof

variable {d : Dim} {f : Space d → ℝ}

def SmoothTest (f : Space d → ℝ) : Prop :=
  (fun x => (f x : ℂ)) ∈ testFunctions (Set.univ : Set (Space d))

lemma smooth_test (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : SmoothTest f :=
  ⟨Complex.ofRealCLM.contDiff.comp hc,hs.comp_left Complex.ofReal_zero,Set.subset_univ _⟩

def coeff (q : Space d) (a : Fin d.toNat) : ℂ := (↑(2 * Real.pi * q a : ℝ) : ℂ) * Complex.I

def four (f : Space d → ℝ) := 𝓕 (fun x => (f x : ℂ))

lemma four_partial (hf : SmoothTest f) (a : Fin d.toNat) (q : Space d) :
    four (dAxis a f) q = coeff q a * four f q := by
  have he : (fun x => (dAxis a f x : ℂ)) = OptimalBalls.pd a (fun x => (f x : ℂ)) :=
    funext fun x => (OptimalBalls.pd_ofReal
      ((OptimalBalls.contDiff_of_ofReal_test hf).differentiable (by simp)) a x).symm
  rw [four, he, OptimalBalls.fourier_pd hf,coeff]
  push_cast
  rfl

lemma SmoothTest.partial (hf : SmoothTest f) (a : Fin d.toNat) : SmoothTest (dAxis a f) :=
  OptimalBalls.pd_ofReal_mem_testFunctions hf a

lemma tested_fourier (hf : SmoothTest f) {g : Space d → ℂ} (hg : Integrable g volume) :
    Integrable (fun q => four f q * 𝓕⁻ g q) volume ∧
      (∫ x, (f x : ℂ) * g x) = ∫ q, four f q * 𝓕⁻ g q := by
  have hi := OptimalBalls.integrable_fourier_of_test hf
  refine ⟨hi.mul_bdd (c := ∫ x, ‖g x‖) (OptimalBalls.continuous_fourierInv hg).aestronglyMeasurable
    (Eventually.of_forall fun q => OptimalBalls.norm_fourierInv_le q),?_⟩
  have he := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ (Space d)))
    Real.continuous_fourierChar continuous_inner.neg hi hg
  rw [show (-(innerₗ (Space d))).flip = -(innerₗ (Space d)).flip from rfl,flip_innerₗ] at he
  change (∫ x, 𝓕⁻ (four f) x * g x) = ∫ q, four f q * 𝓕⁻ g q at he
  rw [show 𝓕⁻ (four f) = (fun x => (f x : ℂ)) from OptimalBalls.fourierInv_fourier_test hf] at he
  exact he

def pair (v w : Space d → Spinor) (q : Space d) := 𝓕⁻ (fun x => ⟪v x,w x⟫_ℂ) q

lemma pair_momentum {v w V W : Space d → Spinor} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (hV : ((𝓕 (hv.toLp _) : Wave d) : Space d → Spinor) =ᵐ[volume] V)
    (hW : ((𝓕 (hw.toLp _) : Wave d) : Space d → Spinor) =ᵐ[volume] W) (q : Space d) :
    Integrable (fun ξ => ⟪V (ξ+q),W ξ⟫_ℂ) volume ∧
      pair v w q = ∫ ξ, ⟪V (ξ+q),W ξ⟫_ℂ := by
  have hp := measurePreserving_add_right (volume : Measure (Space d)) q
  have h₁ := (Lp.memLp (𝓕 (hv.toLp _) : Wave d)).ae_eq hV
  have h₂ := (Lp.memLp (𝓕 (hw.toLp _) : Wave d)).ae_eq hW
  refine ⟨Closure.intInner (h₁.comp_measurePreserving hp) h₂,?_⟩
  have h := Modulation.correlation (hv.toLp _) (hw.toLp _) q
  refine Eq.trans ?_ (h.trans ?_)
  · rw [pair,Real.fourierInv_eq]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp,hw.coeFn_toLp] with x hx hy
    rw [hx,hy]
    rfl
  · apply integral_congr_ae
    filter_upwards [hp.quasiMeasurePreserving.ae hV,hW] with ξ hξ hξ'
    rw [hξ,hξ']

end LocalizationProof

end RoundDrop
