-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityKernel
public import RoundDrop.RigidityDecay

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {b m m' : Space d → ℂ} {M : ℝ}

lemma LocalSymbol.add (h : LocalSymbol m) (h' : LocalSymbol m') :
    LocalSymbol (fun ξ => m ξ + m' ξ) := by
  obtain ⟨T,R,hr,ht,hT⟩ := h
  obtain ⟨S,U,hu,hs,hS⟩ := h'
  refine ⟨T+S,R+U,add_pos hr hu,fun e => ?_,fun x w e he => ?_⟩
  · change ⇑(𝓕 (T e + S e) : Wave d) =ᵐ[volume] _
    rw [FourierTransform.fourier_add]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [ht e,hs e] with ξ h₁ h₂
    simp only [Pi.add_apply,h₁,h₂,add_smul]
  · filter_upwards [hT x w e he,hS x w e he,Lp.coeFn_add (T e) (S e)] with y h₁ h₂ h₃ hy
    have ha := h₁ (fun h => hy (Metric.ball_subset_ball (by linarith : w+R ≤ w+(R+U)) h))
    have hb := h₂ (fun h => hy (Metric.ball_subset_ball (by linarith : w+U ≤ w+(R+U)) h))
    change (T e + S e : Wave d) y = 0
    simp only [h₃,Pi.add_apply,ha,hb,add_zero]

lemma LocalSymbol.scale (h : LocalSymbol m) (z : ℂ) :
    LocalSymbol (fun ξ => z * m ξ) := by
  obtain ⟨T,R,hr,ht,hT⟩ := h
  refine ⟨z • T,R,hr,fun e => ?_,fun x w e he => ?_⟩
  · change ⇑(𝓕 (z • T e) : Wave d) =ᵐ[volume] _
    rw [FourierTransform.fourier_smul]
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [ht e] with ξ h₁
    simp only [Pi.smul_apply,h₁,mul_smul]
  · filter_upwards [hT x w e he,Lp.coeFn_smul z (T e)] with y h₁ h₂ hy
    change (z • T e : Wave d) y = 0
    simp only [h₂,Pi.smul_apply,h₁ hy,smul_zero]

/-- Extrapolated average. Its error is an average of third differences. -/
def smooth (b m : Space d → ℂ) (s : ℝ) (x : Space d) :=
  3 * blur b m s x + (-3) * blur b m (2*s) x + blur b m (3*s) x

lemma local_smooth (h : Average b) (hm : Measurable m)
    (hb : ∀ ξ, ‖m ξ‖ ≤ M) {s : ℝ} (hs : 0 < s) : LocalSymbol (smooth b m s) :=
  (((h.local_blur hm hb hs).scale 3).add
    ((h.local_blur hm hb (by positivity : 0 < 2*s)).scale (-3))).add
      (h.local_blur hm hb (by positivity : 0 < 3*s))

lemma smooth_meas (h : Average b) (hm : Measurable m) (s : ℝ) :
    Measurable (smooth b m s) :=
  ((measurable_const.mul (blur_meas h.meas hm s)).add
    (measurable_const.mul (blur_meas h.meas hm _))).add (blur_meas h.meas hm _)

lemma smooth_error (h : Average b) (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ M)
    (s : ℝ) (x : Space d) :
    smooth b m s x - m x = ∫ t, b t * third m x (s • t) := by
  have h₁ := (blur_int h.int hm hb s x).const_mul (3:ℂ)
  have h₂ := (blur_int h.int hm hb (2*s) x).const_mul (-3:ℂ)
  have h₃ := blur_int h.int hm hb (3*s) x
  have h₀ := h.int.mul_const (m x)
  unfold smooth blur
  rw [← integral_const_mul,← integral_const_mul,← integral_add' h₁ h₂,← integral_add' (h₁.add h₂) h₃,
    show (m x) = (∫ t, b t * m x) from by rw [integral_mul_const,h.total,one_mul],
    ← integral_sub ((h₁.add h₂).add h₃) h₀]
  · apply integral_congr_ae
    filter_upwards with t
    have h2 : x+(2*s) • t = x+s • t+s • t := by module
    have h3 : x+(3*s) • t = x+s • t+s • t+s • t := by module
    simp only [Pi.add_apply,h2,h3,third,Δ₃,Δ₂,Δ₁]
    ring

end Rigidity
end RoundDrop
