-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceSeries

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

lemma row_ext {U V : Row Coeff} (h : ∀ i, U (axisC i) = V (axisC i)) : U = V := by
  apply lp.ext_continuousLinearMap (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  intro z
  change U (lp.single 2 i z) = V (lp.single 2 i z)
  rw [show (lp.single 2 i z : Coeff) = z • axisC i by
    rw [axisC,← lp.single_smul]; simp,map_smul,map_smul,h]

lemma weak_columns {f g : ℕ → Space d → Spinor} (hf : Square f) (hg : Square g)
    {e : Space d} (hw : ∀ i, WeakPartial e (f i) (g i)) (c : Coeff) :
    WeakPartial e (fun x => rows f x c) (fun x => rows g x c) := by
  refine ⟨(row_eval hf.mem_rows c).locallyIntegrable one_le_two,
    (row_eval hg.mem_rows c).locallyIntegrable one_le_two,fun φ hφ hc => ?_⟩
  have H := (hg.mem_rows.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hφ.continuous hc
  have K := (hf.mem_rows.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    ((hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e)))
    (hc.fderiv_apply ℝ e)
  have heq : (∫ x, φ x • rows g x) = -(∫ x, fderiv ℝ φ x e • rows f x) := by
    apply row_ext
    intro i
    rw [ContinuousLinearMap.integral_apply H,neg_apply,
      ContinuousLinearMap.integral_apply K]
    have ha : (∫ x, (φ x • rows g x) (axisC i)) = ∫ x, φ x • g i x := by
      apply integral_congr_ae
      filter_upwards [hg.single] with x hx
      simp [hx]
    rw [ha,(hw i).2.2 φ hφ hc]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hf.single] with x hx
    simp [hx]
  have ht := congrArg (fun T : Row Coeff => T c) heq
  simpa only [ContinuousLinearMap.integral_apply H,ContinuousLinearMap.integral_apply K,
    neg_apply,smul_apply] using ht

structure Columns (d : Dim) where
  f : ℕ → Space d → Spinor
  g : Fin d.toNat → ℕ → Space d → Spinor
  val : Square f
  grad : ∀ a, Square (g a)
  h1 : ∀ i, H1 (whole d) (f i) (fun a => g a i)

namespace Columns

variable (C : Columns d) (n : Space d → Direction)

def frame : Frame d Coeff := ⟨rows C.f,fun a => rows (C.g a),n⟩

theorem sobolev : (C.frame n).Sobolev :=
  ⟨C.val.mem_rows,fun a => (C.grad a).mem_rows,fun c =>
    ⟨row_eval C.val.mem_rows c,fun a => ⟨row_eval (C.grad a).mem_rows c,
      weak_columns C.val (C.grad a) (fun i => ((C.h1 i).2 a).2) c⟩⟩⟩

theorem density :
    ∀ᵐ x ∂volume, HasSum (fun i => ‖C.f i x‖^2) ((C.frame n).rho x) := by
  filter_upwards [C.val.single] with x hx
  simpa only [Frame.rho,frame,standard,hx] using row_sq standard (rows C.f x)

theorem kinetic :
    ∀ᵐ x ∂volume, ∀ (P : Line),
      HasSum (fun i => ∑ a, term d P (C.g a i x)) (∑ a, costSq d P ((C.frame n).D a x)) := by
  filter_upwards [ae_all_iff.mpr fun a => (C.grad a).single] with x hx P
  refine hasSum_sum fun a _ => ?_
  simpa only [frame,standard,hx] using row_terms d standard P (rows (C.g a) x)

theorem test {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    HasSum (fun i => ‖∫ x, ⟪C.f i x,v x⟫_ℂ‖^2) (‖response (C.frame n).A v‖^2) := by
  convert standard.parseval (response (C.frame n).A v) using 1
  funext i
  rw [response_pair (C.sobolev n).val hv]
  congr 2
  apply integral_congr_ae
  filter_upwards [C.val.single] with x hx
  simp only [frame,standard,hx]

theorem fixes (P : Space d → Line) (hP : ∀ i, ∀ᵐ x ∂volume, P x (C.f i x) = C.f i x) :
    ∀ᵐ x ∂volume, ∀ c, P x ((C.frame n).A x c) = (C.frame n).A x c := by
  filter_upwards [ae_all_iff.mpr hP,C.val.single] with x hx he
  have h : (P x).comp (rows C.f x) = rows C.f x := by
    apply row_ext
    intro i
    rw [ContinuousLinearMap.comp_apply,he,hx]
  exact fun c => DFunLike.congr_fun h c

end Columns

end RoundDrop.Splice
