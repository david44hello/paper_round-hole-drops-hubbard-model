-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalSequence
public import RoundDrop.VariationalForm

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho
open scoped ComplexConjugate
open Wave

variable {d : Dim} {j m : ℕ} {F : Tuple d j} {G : Tuple d m}

def Perp (hg : Frame F G) (w : Wave F) := ∀ i, mass (hg.wave i) w = 0

lemma rayleigh_unit (hf : Competitor (whole d) F) (hj : 1 ≤ j) (hg : Optimal F G)
    (w : Wave F) (hp : Perp hg.1 w) (hn : mass w w = 1) :
    0 ≤ (residual (levels F m) w w).re := by
  let H : Tuple d 1 := ⟨fun _ => w.val, fun _ => w.grad⟩
  have hh : Frame F H := by
    refine ⟨fun _ => w.sob, ?_, w.fixed.mono fun _ hx _ => hx⟩
    ext i k
    change mass w w = _
    rw [hn, Subsingleton.elim i k, Matrix.one_apply_eq]
  have hu := prepend_frame hg.1 hh hp
  have hle := (infTrace_glb hf hj _).1 (hu.mem hf)
  rw [split_first hf.1 hu, rest_prepend, hg.2] at hle
  change infTrace F (m+1) ≤ orbitalCost F w.grad + infTrace F m at hle
  rw [Wave.residual, form_self, hn, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  exact sub_nonneg.mpr (sub_le_iff_le_add.mpr hle)

/-- The next level is a lower bound for every Rayleigh quotient on the
orthogonal complement of an optimal frame. -/
theorem rayleigh (hf : Competitor (whole d) F) (hj : 1 ≤ j) (hg : Optimal F G)
    (w : Wave F) (hp : Perp hg.1 w) : 0 ≤ (residual (levels F m) w w).re := by
  let t : ℝ := ∫ x, ‖w.val x‖ ^ 2
  have ht : 0 ≤ t := integral_nonneg fun _ => sq_nonneg _
  rcases ht.eq_or_lt with hz | hpos
  · have hzero : mass w w = 0 := (mass_self w).trans (by
      change (t : ℂ) = 0
      rw [← hz,Complex.ofReal_zero])
    rw [Wave.residual,form_self,hzero,mul_zero,sub_zero,Complex.ofReal_re]
    exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (sq_nonneg _) (mul_nonneg (alpha_pos d).le (sq_nonneg _))
  let z : ℝ := (Real.sqrt t)⁻¹
  have hzn : z ^ 2 * t = 1 := by
    unfold z
    rw [inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  have hn : mass (w.scale z) (w.scale z) = 1 := by
    rw [mass_scale,← mass_conj, mass_scale,map_mul,Complex.conj_ofReal,mass_conj,mass_self]
    simpa [t,sq,mul_assoc] using congrArg Complex.ofReal hzn
  have hperp : Perp hg.1 (w.scale z) := fun i => by rw [mass_scale,hp i,mul_zero]
  have hr := rayleigh_unit hf hj hg _ hperp hn
  rw [residual_scale,residual_scale_left,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  exact nonneg_of_mul_nonneg_right hr (by unfold z; positivity)

lemma residual_zero (hf : Competitor (whole d) F) (hj : 1 ≤ j) (hg : Optimal F G)
    {u w : Wave F} (hu : Perp hg.1 u) (hw : Perp hg.1 w)
    (he : residual (levels F m) u u = 0) : residual (levels F m) u w = 0 := by
  let c := levels F m
  by_contra hn
  have hn' : residual c w u ≠ 0 := by
    intro h
    exact hn ((residual_conj c w u).symm.trans (by rw [h,map_zero]))
  let z := -(residual c w w + 1) / residual c w u
  have hz : z * residual c w u = -(residual c w w + 1) := div_mul_cancel₀ _ hn'
  have hz' : conj z * residual c u w = -(residual c w w + 1) := by
    simpa only [map_mul,map_neg,map_add,map_one,residual_conj] using congrArg (conj : ℂ → ℂ) hz
  have hp : Perp hg.1 (w.add (u.scale z)) := fun i => by
    rw [mass_add,mass_scale,hu i,hw i,mul_zero,add_zero]
  have hr := rayleigh hf hj hg _ hp
  change residual c u u = 0 at he
  change 0 ≤ (residual c _ _).re at hr
  rw [residual_add_left hf.1.1, residual_scale_left, residual_add hf.1.1,
    residual_add hf.1.1, residual_scale, residual_scale, he, mul_zero, add_zero, hz, hz'] at hr
  simp only [Complex.add_re,Complex.neg_re,Complex.one_re] at hr
  linarith only [hr, rayleigh hf hj hg w hw]

end Variational
end RoundDrop
