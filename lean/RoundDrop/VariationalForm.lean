-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalFrame

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho
open scoped ComplexConjugate

variable {d : Dim} {j m : ℕ} {F : Tuple d j} {G : Tuple d m}

/-- One vector of the fixed form domain, including its weak derivatives. -/
structure Wave (F : Tuple d j) where
  val : Space d → Spinor
  grad : Fin d.toNat → Space d → Spinor
  sob : H1 (whole d) val grad
  fixed : ∀ᵐ x ∂volume, fibreMap F x (val x) = val x

def Frame.wave (hg : Frame F G) (i : Fin m) : Wave F :=
  ⟨G.value i, G.grad i, hg.sob i, hg.fixed.mono fun _ hx => hx i⟩

namespace Wave

def add (u v : Wave F) : Wave F where
  val x := u.val x + v.val x
  grad a x := u.grad a x + v.grad a x
  sob := ⟨u.sob.1.add v.sob.1, fun a => ⟨(u.sob.2 a).1.add (v.sob.2 a).1,
    weak_add (u.sob.2 a).2 (v.sob.2 a).2⟩⟩
  fixed := by
    filter_upwards [u.fixed,v.fixed] with x hx hy
    rw [map_add,hx,hy]

def scale (u : Wave F) (z : ℂ) : Wave F where
  val x := z • u.val x
  grad a x := z • u.grad a x
  sob := ⟨u.sob.1.const_smul z, fun a => ⟨(u.sob.2 a).1.const_smul z,
    weak_smul (u.sob.2 a).2 z⟩⟩
  fixed := by
    filter_upwards [u.fixed] with x hx
    rw [map_smul,hx]

def mass (u v : Wave F) := ∫ x, ⟪u.val x,v.val x⟫_ℂ

def integrand (u v : Wave F) (x : Space d) :=
  ∑ a, (⟪fibreMap F x (u.grad a x),fibreMap F x (v.grad a x)⟫_ℂ +
    (alpha d : ℂ) * ⟪u.grad a x - fibreMap F x (u.grad a x),
      v.grad a x - fibreMap F x (v.grad a x)⟫_ℂ)

def form (u v : Wave F) := ∫ x, integrand u v x

def residual (c : ℝ) (u v : Wave F) := form u v - (c : ℂ) * mass u v

lemma mass_self (u : Wave F) : mass u u = ((∫ x, ‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [mass, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, integral_complex_ofReal]

lemma form_self (u : Wave F) : form u u = (orbitalCost F u.grad : ℂ) := by
  simp only [form, integrand, orbitalCost, Closure.Q, ← integral_complex_ofReal,
    Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  rfl

lemma mass_conj (u v : Wave F) : conj (mass u v) = mass v u := by
  simp only [mass, ← integral_conj, inner_conj_symm]

lemma form_conj (u v : Wave F) : conj (form u v) = form v u := by
  simp only [form, integrand, ← integral_conj, map_sum, map_add, map_mul,
    Complex.conj_ofReal, inner_conj_symm]

lemma residual_conj (c : ℝ) (u v : Wave F) : conj (residual c u v) = residual c v u := by
  rw [residual,residual,map_sub,map_mul,Complex.conj_ofReal,form_conj,mass_conj]

lemma mass_scale (u v : Wave F) (z : ℂ) : mass u (v.scale z) = z * mass u v := by
  simp only [mass,scale,inner_smul_right,integral_const_mul]

lemma form_scale (u v : Wave F) (z : ℂ) : form u (v.scale z) = z * form u v := by
  unfold form
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integrand,scale,map_smul,← smul_sub,inner_smul_right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma residual_scale (c : ℝ) (u v : Wave F) (z : ℂ) :
    residual c u (v.scale z) = z * residual c u v := by
  rw [residual,residual,form_scale,mass_scale]
  ring

lemma residual_scale_left (c : ℝ) (u v : Wave F) (z : ℂ) :
    residual c (u.scale z) v = conj z * residual c u v := by
  rw [← residual_conj, residual_scale,map_mul,residual_conj]

lemma mass_add (u v w : Wave F) : mass u (v.add w) = mass u v + mass u w := by
  simp only [mass,add,inner_add_right]
  exact integral_add (pairing u.sob.1 v.sob.1) (pairing u.sob.1 w.sob.1)

lemma integrable (hf : SobolevTuple (whole d) F) (u v : Wave F) :
    Integrable (integrand u v) volume := by
  refine integrable_finsetSum _ fun a _ => ?_
  have hu := (u.sob.2 a).1
  have hv := (v.sob.2 a).1
  have hp := projected_memLp hf hu
  have hq := projected_memLp hf hv
  exact (pairing hp hq).add ((pairing (hu.sub hp) (hv.sub hq)).const_mul _)

lemma form_add (hf : SobolevTuple (whole d) F) (u v w : Wave F) :
    form u (v.add w) = form u v + form u w := by
  unfold form
  rw [← integral_add (integrable hf u v) (integrable hf u w)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integrand,add,map_add,add_sub_add_comm,inner_add_right,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma residual_add (hf : SobolevTuple (whole d) F) (c : ℝ) (u v w : Wave F) :
    residual c u (v.add w) = residual c u v + residual c u w := by
  rw [residual,residual,residual,form_add hf,mass_add]
  ring

lemma residual_add_left (hf : SobolevTuple (whole d) F) (c : ℝ) (u v w : Wave F) :
    residual c (u.add v) w = residual c u w + residual c v w := by
  rw [← residual_conj,residual_add hf,map_add,residual_conj,residual_conj]

end Wave

lemma Frame.mass_wave (hg : Frame F G) (i k : Fin m) :
    (hg.wave i).mass (hg.wave k) = if i = k then 1 else 0 := by
  change gram (whole d) G i k = _
  rw [hg.orth,Matrix.one_apply]

end Variational
end RoundDrop
