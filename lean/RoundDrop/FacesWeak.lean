-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Core
public import HubbardRegion.Closed.Scalar

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces.Packets
open Set
open scoped Classical

open OAI.Bernoulli.LipschitzSobolev

variable {d : Dim} {L : NNReal} {ψ : Space d → ℝ} {f : Space d → Spinor}

lemma partial_mem (hl : LipschitzWith L ψ) (hc : HasCompactSupport ψ) (v : Space d) :
    MemLp (fun x => fderiv ℝ ψ x v) 2 volume := by
  have hm := (h1_compact hl hc).2.1
  rw [Measure.restrict_univ] at hm
  simpa only [inner_gradient_left] using hm.inner_const (𝕜 := ℝ) v

private lemma weak_pair (hl : LipschitzWith L ψ) (hc : HasCompactSupport ψ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (v : Space d) :
    (∫ x, ψ x • fderiv ℝ f x v) = -(∫ x, fderiv ℝ ψ x v • f x) := by
  have hfd := (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have h1 : Integrable (fun x => ψ x • fderiv ℝ f x v) volume :=
    (hl.continuous.smul hfd).integrable_of_hasCompactSupport
    (hc.smul_right (f' := fun x => fderiv ℝ f x v))
  have h2 := ((partial_mem hl hc v).locallyIntegrable one_le_two).integrable_smul_right_of_hasCompactSupport
    hf.continuous hfc
  apply ext_inner_left ℝ
  intro z
  have hg : ContDiff ℝ ∞ (fun x => ⟪z, f x⟫_ℝ) := contDiff_const.inner ℝ hf
  have hgc : HasCompactSupport (fun x => ⟪z, f x⟫_ℝ) :=
    hfc.comp_left (g := fun w => ⟪z,w⟫_ℝ) (inner_zero_right _)
  have he := weakGradient hl univ _ ⟨hg,hgc,subset_univ _⟩ v
  have hd (x) : fderiv ℝ (fun y => ⟪z,f y⟫_ℝ) x v = ⟪z,fderiv ℝ f x v⟫_ℝ := by
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) (hf.differentiable (by simp) x),
      fderiv_const_apply]
    simp
  rw [inner_neg_right, ← integral_inner h1, ← integral_inner h2]
  simpa only [setIntegral_univ,hd,inner_gradient_left,real_inner_smul_right] using he

/-- Product rule for a compact Lipschitz amplitude and any smooth spinor.
The local integrability hypothesis is automatic for square-integrable rows. -/
lemma weak_product (hl : LipschitzWith L ψ) (hc : HasCompactSupport ψ)
    (hf : ContDiff ℝ ∞ f) (v : Space d)
    (hg : LocallyIntegrable (fun x => fderiv ℝ ψ x v • f x + ψ x • fderiv ℝ f x v) volume) :
    WeakPartial v (fun x => ψ x • f x)
      (fun x => fderiv ℝ ψ x v • f x + ψ x • fderiv ℝ f x v) := by
  refine ⟨(hl.continuous.smul hf.continuous).locallyIntegrable,hg,fun φ hφ hφc => ?_⟩
  have htest : HasCompactSupport (fun x => φ x • f x) := hφc.smul_right
  have he := weak_pair (f := fun x => φ x • f x) hl hc (hφ.smul hf) htest v
  have hd (x) : fderiv ℝ (fun y => φ y • f y) x v =
      φ x • fderiv ℝ f x v + fderiv ℝ φ x v • f x := by
    rw [fderiv_fun_smul (hφ.differentiable (by simp) x) (hf.differentiable (by simp) x)]
    rfl
  let u (x) := ψ x • φ x • fderiv ℝ f x v
  let w (x) := ψ x • fderiv ℝ φ x v • f x
  let t (x) := fderiv ℝ ψ x v • φ x • f x
  have hu : Integrable u volume := by
    have hdf := (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
    exact (hl.continuous.smul (hφ.continuous.smul hdf)).integrable_of_hasCompactSupport hc.smul_right
  have hw : Integrable w volume := by
    have hdφ := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
    exact (hl.continuous.smul (hdφ.smul hf.continuous)).integrable_of_hasCompactSupport hc.smul_right
  have ht : Integrable t volume :=
    ((partial_mem hl hc v).locallyIntegrable one_le_two).integrable_smul_right_of_hasCompactSupport
      (hφ.continuous.smul hf.continuous) htest
  simp only [hd,smul_add] at he
  change (∫ x, u x + w x) = -(∫ x, t x) at he
  rw [integral_add hu hw] at he
  simp only [smul_add,smul_comm (φ _) (fderiv ℝ ψ _ v),smul_comm (φ _) (ψ _),
    smul_comm (fderiv ℝ φ _ v) (ψ _)]
  change (∫ x, t x + u x) = -(∫ x, w x)
  rw [integral_add ht hu]
  rw [eq_neg_iff_add_eq_zero,add_assoc,he,add_neg_cancel]

end Faces.Packets
end RoundDrop
