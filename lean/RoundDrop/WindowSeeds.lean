-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowProject
public import RoundDrop.SpinFramePatch

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open scoped FourierTransform
open HubbardSurface.Sec1 HubbardRegion.Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j} {p : Direction} {B : Set (Space d)}
  {f u : Space d → Spinor} {g w : Fin d.toNat → Space d → Spinor} {η : ℝ}

open SpinFrame
variable {R : ℝ}

/-- A larger smooth cutoff with a prescribed small Lipschitz constant. -/
lemma surround (d : Dim) (_hR : 0 < R) (hη : 0 < η) :
    ∃ W : ℝ, 0 < W ∧ ∀ y : Space d, ∃ ψ : Space d → ℝ, ContDiff ℝ ∞ ψ ∧
      HasCompactSupport ψ ∧ (∀ s, ψ s ∈ Set.Icc (0:ℝ) 1) ∧
      Function.support ψ ⊆ Metric.ball y W ∧ (∀ s ∈ Metric.ball y R, ψ s = 1) ∧
      ∀ a s, (fderiv ℝ ψ s (axis (d := d) a))^2 ≤ η := by
  let b : ContDiffBump (0 : Space d) := ⟨1,2,one_pos,by norm_num⟩
  obtain ⟨C,hC⟩ := (show ContDiff ℝ ∞ b from b.contDiff).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport (by simp)
  have h₁ : ContinuousAt (fun a : ℝ => a*R) 0 := by fun_prop
  have h₂ : ContinuousAt (fun a : ℝ => ((C:ℝ)*a)^2) 0 := by fun_prop
  have hv : ∀ᶠ a : ℝ in 𝓝 0, a*R < 1 ∧ ((C:ℝ)*a)^2 < η :=
    (h₁.eventually (gt_mem_nhds (by simp))).and (h₂.eventually (gt_mem_nhds (by simpa using hη)))
  obtain ⟨a,ha,h₃,h₄⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨2/a,by positivity,fun y => ?_⟩
  let L := fun s : Space d => a • (s-y)
  let ψ := b ∘ L
  have hs : Function.support ψ ⊆ Metric.ball y (2/a) := by
    intro s h
    have hh : L s ∈ Metric.ball (0 : Space d) b.rOut := by rw [← b.support_eq]; exact h
    dsimp only [L] at hh
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hh
    rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀' ha]
    exact hh
  have hc : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall y (2/a))
    fun s h => Classical.byContradiction fun hn => h (Metric.ball_subset_closedBall (hs hn))
  refine ⟨ψ,b.contDiff.comp (by unfold L; fun_prop),hc,fun _ => ⟨b.nonneg,b.le_one⟩,hs,?_,?_⟩
  · intro s h
    apply b.one_of_mem_closedBall
    dsimp only [L]
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    rw [Metric.mem_ball,dist_eq_norm] at h
    exact ((mul_lt_mul_of_pos_left h ha).trans h₃).le
  · intro i s
    let a' : NNReal := ⟨a,ha.le⟩
    have ht : LipschitzWith a' L := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp [L,a',dist_eq_norm,← smul_sub,norm_smul,abs_of_pos ha]
      exact le_rfl
    have he := ((fderiv ℝ ψ s).le_opNorm (axis (d := d) i))
    rw [show ‖axis (d := d) i‖ = 1 by simp [axis],mul_one] at he
    have hu := he.trans (norm_fderiv_le_of_lipschitz ℝ (hC.comp ht))
    rw [Real.norm_eq_abs] at hu
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans h₄.le

lemma seeds (d : Dim) (hη : 0 < η) :
    ∃ W : ℝ, 0 < W ∧ ∀ y : Space d, ∀ p : Direction, ‖p‖ = 1 →
      ∃ u w ψ, Seed (Metric.ball y W) p η u w ψ := by
  have hk := mul_pos (kappaConst_pos d) hη
  obtain ⟨R,M,hR,hM,hb⟩ := wide_bump d hk
  obtain ⟨W,hW,hψ⟩ := surround d hR hk
  refine ⟨W,hW,fun y p hp => ?_⟩
  obtain ⟨b,hb⟩ := hb y
  obtain ⟨ψ,hs,hc,h₁,h₂,h₃,h₄⟩ := hψ y
  let v := (Real.sqrt M)⁻¹ • baseSpinor p
  have hv : ‖v‖^2 = M⁻¹ := by
    simp [v,norm_smul,baseSpinor_norm hp,inv_pow,Real.sq_sqrt hM.le]
  let u := fun s => b s • v
  let w := fun (a : Fin d.toNat) (s : Space d) => fderiv ℝ u s (axis a)
  have hu : ContDiff ℝ ∞ u := hb.smooth.smul contDiff_const
  have ht : HasCompactSupport u := hb.compact.smul_right
  have hg : H1 (whole d) u w := by
    refine ⟨hu.continuous.memLp_of_hasCompactSupport (μ := volume) ht,fun a => ⟨?_,?_⟩⟩
    · exact ((hu.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := axis (d := d) a))).memLp_of_hasCompactSupport (μ := volume)
          (ht.fderiv_apply ℝ _)
    · exact weakPartial_of_C1 _ (hu.of_le (by simp))
  refine ⟨u,w,ψ,⟨hg,?_,?_,?_,?_,hs,hc,h₁,h₂,h₄⟩⟩
  · simp only [u,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hv,integral_mul_const,hb.mass]
    exact mul_inv_cancel₀ hM.ne'
  · intro s
    simp only [u,v,HubbardRegion.Smooth.proj_real,baseSpinor_fix hp]
  · have he (s) : slope w s = bumpSlope b s * M⁻¹ := by
      unfold slope bumpSlope
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [w,u,fderiv_smul_const (hb.smooth.differentiable (by simp) s),
        ContinuousLinearMap.smulRight_apply,norm_smul,mul_pow,hv,Real.norm_eq_abs,sq_abs]
    simp_rw [he]
    rw [integral_mul_const,← div_eq_mul_inv,div_le_iff₀ hM]
    exact hb.slow
  · intro s
    by_cases hm : b s = 0
    · simp [u,hm]
    rw [h₃ s (hb.inside hm),one_smul]

end RoundDrop.SpectralWindow
