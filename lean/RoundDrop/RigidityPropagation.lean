-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityHigh

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim}

def Acts (m : Space d → ℂ) (T : Wave d →L[ℂ] Wave d) :=
  ∀ e : Wave d, ⇑(𝓕 (T e) : Wave d) =ᵐ[volume] fun ξ => m ξ • (𝓕 e : Wave d) ξ

def Propagates (T : Wave d →L[ℂ] Wave d) (R : ℝ) :=
  ∀ x w e, Supported e x w → Supported (T e) x (w+R)

def LocalSymbol (m : Space d → ℂ) :=
  ∃ T R, 0 < R ∧ Acts m T ∧ Propagates T R

lemma bounded_action {m : Space d → ℂ} (hm : Measurable m) {M : ℝ} (hb : ∀ x, ‖m x‖ ≤ M) :
    ∃ T, Acts m T := by
  have hn : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hi (v : Wave d) : MemLp (fun ξ => m ξ • v ξ) 2 volume := by
    refine ((Lp.memLp v).norm.const_mul M).mono' (hm.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable v)) ?_
    exact Eventually.of_forall fun ξ => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  let A : Wave d →ₗ[ℂ] Wave d :=
    { toFun := fun v => (hi v).toLp _
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [(hi (v+w)).coeFn_toLp,(hi v).coeFn_toLp,(hi w).coeFn_toLp,
          Lp.coeFn_add v w,Lp.coeFn_add ((hi v).toLp _) ((hi w).toLp _)] with ξ h a b c e
        simp only [h,a,b,c,e,Pi.add_apply,smul_add]
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [(hi (c • v)).coeFn_toLp,(hi v).coeFn_toLp,
          Lp.coeFn_smul c v,Lp.coeFn_smul c ((hi v).toLp _)] with ξ h a b e
        simp only [RingHom.id_apply,h,a,b,e,Pi.smul_apply]
        rw [smul_comm] }
  have ha (v : Wave d) : ‖A v‖ ≤ M * ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ M * ‖v‖),mul_pow,
      wave_norm (v := A v) (hi v).coeFn_toLp, wave_norm (v := v) (by rfl),← integral_const_mul]
    apply integral_mono ((hi v).integrable_norm_pow (p := 2) (by decide))
      (((Lp.memLp v).integrable_norm_pow (p := 2) (by decide)).const_mul _)
    intro ξ
    dsimp only
    rw [norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb ξ) 2) (sq_nonneg _)
  let F := (Lp.fourierTransformₗᵢ (Space d) Spinor).toContinuousLinearEquiv
  let T := F.symm.toContinuousLinearMap.comp ((A.mkContinuous M ha).comp F.toContinuousLinearMap)
  refine ⟨T,fun e => ?_⟩
  change ⇑(𝓕 (𝓕⁻ (A (𝓕 e))) : Wave d) =ᵐ[volume] _
  rw [FourierTransform.fourier_fourierInv_eq]
  exact (hi _).coeFn_toLp

lemma inverse_product {m : Space d → ℂ} (hm : Integrable m volume)
    {e : Wave d} (he : Integrable (⇑e) volume) (y : Space d) :
    𝓕⁻ (fun ξ => m ξ • 𝓕 (⇑e) ξ) y = ∫ t, 𝓕⁻ m (y-t) • e t := by
  let b := fun ξ => Complex.exp (↑(2 * Real.pi * ⟪ξ,y⟫_ℝ) * Complex.I) * m ξ
  have hi : Integrable b volume := by
    refine hm.norm.mono' ((show Continuous (fun ξ : Space d =>
      Complex.exp (↑(2 * Real.pi * ⟪ξ,y⟫_ℝ) * Complex.I)) by fun_prop).aestronglyMeasurable.mul
        hm.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun _ => by simp only [b,norm_mul,Complex.norm_exp_ofReal_mul_I,
      one_mul,le_refl]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
    Real.continuous_fourierChar continuous_inner hi he
  rw [flip_innerₗ] at h
  change (∫ t, 𝓕 b t • e t) = ∫ ξ, b ξ • 𝓕 (⇑e) ξ at h
  have hb (t : Space d) : 𝓕 b t = 𝓕⁻ m (y-t) := by
    rw [Real.fourier_eq',Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [b,smul_eq_mul,inner_sub_right,← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hb] at h
  rw [h,Real.fourierInv_eq']
  simp only [b,mul_smul]

lemma propagation_integrable {m : Space d → ℂ} {T : Wave d →L[ℂ] Wave d}
    (ht : Acts m T) (hm : Integrable m volume) {R : ℝ}
    (hr : ∀ t, R ≤ ‖t‖ → 𝓕⁻ m t = 0) : Propagates T R := by
  intro x w e he
  have hi := test_l1 Metric.isOpen_ball.measurableSet measure_ball_ne_top he
  have hft := Plancherel.forward_ae hi (Lp.memLp e)
  rw [show (Lp.memLp e).toLp (⇑e) = e from Lp.ext (Lp.memLp e).coeFn_toLp] at hft
  let b := fun ξ => m ξ • 𝓕 (⇑e) ξ
  have hb : ⇑(𝓕 (T e) : Wave d) =ᵐ[volume] b := (ht e).trans
    (hft.mono fun _ hx => by simp only [b,hx])
  have hb2 : MemLp b 2 volume := (Lp.memLp _).ae_eq hb
  have hb1 : Integrable b volume := by
    refine (hm.norm.mul_const (∫ t, ‖e t‖)).mono' hb2.aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _))
  have hback := Plancherel.inverse_ae hb1 hb2
  rw [show hb2.toLp b = 𝓕 (T e) from Lp.ext (hb2.coeFn_toLp.trans hb.symm),
    FourierTransform.fourierInv_fourier_eq] at hback
  filter_upwards [hback] with y hy hn
  rw [hy,inverse_product hm hi]
  apply integral_eq_zero_of_ae
  filter_upwards [he] with t h
  by_cases hm' : t ∈ Metric.ball x w
  · have hp : R ≤ ‖y-t‖ := by
      rw [Metric.mem_ball] at hn hm'
      rw [← dist_eq_norm]
      linarith [dist_triangle y t x]
    simp [hr _ hp]
  simp [h hm']

end Rigidity
end RoundDrop
