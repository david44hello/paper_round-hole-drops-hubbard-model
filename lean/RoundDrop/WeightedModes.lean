-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PartialSums
public import RoundDrop.FourierPair
import all OptimalBalls.LocalError

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace LocalizationProof
open Orbitals
variable {d : Dim} {u : Orbitals d} {f : Space d → ℝ}

lemma norm_mode (h : u.IsState) (i : ℕ) :
    (∫ x, u.ν i * ‖u.G i x‖^2) = u.ν i := by
  rw [integral_const_mul]
  rcases (h.weights i).1.eq_or_lt with hi|hi
  · simp [← hi]
  have hv : MemLp (u.G i) 2 volume := (h.h1 i).1
  have he := integral_re (Closure.intInner hv hv)
  rw [h.gram i i hi hi,ite_eq_left rfl] at he
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    RCLike.re_to_complex,Complex.ofReal_re,Complex.one_re] at he
  rw [he,mul_one]

lemma SmoothTest.facts (hf : SmoothTest f) : Continuous f ∧ HasCompactSupport f :=
  ⟨(OptimalBalls.contDiff_of_ofReal_test hf).continuous,OptimalBalls.hasCompactSupport_of_ofReal_test hf⟩

lemma rho_series (h : u.IsState) (hf : SmoothTest f) :
    Series (fun i x => f x * (u.ν i * ‖u.G i x‖^2)) (fun x => f x * u.rho x) := by
  have hi (i : ℕ) : Integrable (fun x => u.ν i * ‖u.G i x‖^2) volume :=
    ((h.h1 i).1.integrable_norm_pow (p := 2) (by decide)).const_mul _
  exact Series.nonneg hi (fun i x => mul_nonneg (h.weights i).1 (sq_nonneg _))
    (by simp_rw [norm_mode h]; exact h.mass_sum) hf.facts.1 hf.facts.2

lemma band_series (h : u.IsState) (hf : SmoothTest f) {g : Space d → ℝ}
    (hi : ∀ i, Integrable (u.frequencyDensity g i) volume)
    (hs : Summable (u.channelEnergy g)) :
    Series (fun i x => f x * (u.ν i * u.frequencyDensity g i x))
      (fun x => f x * ∑' i, u.ν i * u.frequencyDensity g i x) := by
  exact Series.nonneg (fun i => (hi i).const_mul (u.ν i))
    (fun i x => mul_nonneg (h.weights i).1 (u.frequency_nonneg g i x))
    (by simp_rw [integral_const_mul]; exact hs) hf.facts.1 hf.facts.2

lemma kinetic_series (h : u.IsState) (hf : SmoothTest f) :
    Series (fun i x => f x * (u.ν i * u.orbital i x)) (fun x => f x * u.kineticAt x) := by
  exact Series.nonneg (fun i => (h.orbital_int i).const_mul (u.ν i))
    (fun i x => mul_nonneg (h.weights i).1 (u.orbital_nonneg i x))
    (by simp_rw [integral_const_mul]; exact h.trial.total) hf.facts.1 hf.facts.2

lemma normal_series (h : u.IsState) (hf : SmoothTest f) :
    Series (fun i x => f x * (u.ν i * u.normal i x)) (fun x => f x * u.D₂ x) := by
  exact Series.nonneg (fun i => (h.normal_int i).const_mul (u.ν i))
    (fun i _ => mul_nonneg (h.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (by simp_rw [integral_const_mul]; exact h.normal_sum) hf.facts.1 hf.facts.2

def cross (u : Orbitals d) (a : Fin d.toNat) (i : ℕ) (x : Space d) :=
  u.ν i * (⟪u.G i x,u.grad i a x⟫_ℂ).re

lemma cross_bound (h : u.IsState) (a : Fin d.toNat) (i : ℕ) :
    Integrable (cross u a i) volume ∧ (∫ x, ‖cross u a i x‖) ≤ u.traceH1 i := by
  have hv : MemLp (u.G i) 2 volume := (h.h1 i).1
  have hg : MemLp (u.grad i a) 2 volume := ((h.h1 i).2 a).1
  have hi : Integrable (cross u a i) volume := ((Closure.intInner hv hg).re).const_mul _
  have hm := (hv.integrable_norm_pow (p := 2) (by decide)).const_mul (u.ν i)
  have hd := (hg.integrable_norm_pow (p := 2) (by decide)).const_mul (u.ν i)
  refine ⟨hi,?_⟩
  have hl : (∫ x, ‖cross u a i x‖) ≤
      ∫ x, u.ν i * ‖u.G i x‖^2 + u.ν i * ‖u.grad i a x‖^2 := by
    refine integral_mono hi.norm (hm.add hd) fun x => ?_
    rw [cross,norm_mul,Real.norm_of_nonneg (h.weights i).1,← mul_add,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (h.weights i).1
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    nlinarith only [sq_nonneg (‖u.G i x‖ - ‖u.grad i a x‖), sq_nonneg ‖u.G i x‖,sq_nonneg ‖u.grad i a x‖]
  rw [integral_add hm hd,norm_mode h,integral_const_mul] at hl
  rw [traceH1,mul_add,mul_one]
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun b => ∫ x, ‖u.grad i b x‖^2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)) (h.weights i).1))

lemma cross_series (h : u.IsState) (hf : SmoothTest f) (a : Fin d.toNat) :
    Series (fun i x => dAxis a f x * cross u a i x)
      (fun x => dAxis a f x * u.halfSlope a x) := by
  have ha := (hf.partial a).facts
  exact Series.weighted (fun i => (cross_bound h a i).1)
    (Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      (fun i => (cross_bound h a i).2) h.finite) ha.1 ha.2

end LocalizationProof

end RoundDrop
