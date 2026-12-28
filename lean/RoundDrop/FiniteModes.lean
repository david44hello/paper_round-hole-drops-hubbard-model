-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SingleMode

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open RoundDrop.Compact

namespace LocalizationProof
variable {d : Dim} {u : Orbitals d} {f : Space d → ℝ}

def modeKernel (u : Orbitals d) (i : ℕ) (q ξ : Space d) :=
  (u.ν i : ℂ) * ((difference q ξ : ℂ) * overlap u i q ξ)

lemma finite_match (hf : SmoothTest f) (h : u.IsState) (S : Finset ℕ) :
    Match f (fun x => (↑(∑ i ∈ S, u.ν i * modeCost u i f x : ℝ) : ℂ))
      (fun q ξ => ∑ i ∈ S, modeKernel u i q ξ) := by
  have ha (i : ℕ) : Match f (fun x => (u.ν i : ℂ) * (modeCost u i f x : ℂ))
      (modeKernel u i) := by
    rcases (h.weights i).1.eq_or_lt with hi|hi
    · unfold modeKernel
      constructor <;> simp [← hi]
    exact mode_match hf h hi
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  exact Match.sum (fun i _ => ha i)

lemma finite_kernel (h : u.IsState) (q ξ : Space d) (S : Finset ℕ) :
    ‖∑ i ∈ S, modeKernel u i q ξ‖ ≤
      symbol q ξ * occupation u S ξ + symbol (-q) (ξ+q) * occupation u S (ξ+q) := by
  rw [symbol_neg,← mul_add,occupation,occupation,← Finset.sum_add_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have he : ‖overlap u i q ξ‖ ≤ ‖𝓕 (u.G i) ξ‖^2 + ‖𝓕 (u.G i) (ξ+q)‖^2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith only [sq_nonneg (‖𝓕 (u.G i) ξ‖ - ‖𝓕 (u.G i) (ξ+q)‖),
      sq_nonneg ‖𝓕 (u.G i) ξ‖,sq_nonneg ‖𝓕 (u.G i) (ξ+q)‖]
  rw [modeKernel,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (h.weights i).1,Real.norm_eq_abs,← mul_add,mul_left_comm (symbol _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (difference_bound q ξ) he (norm_nonneg _)
    (symbol_pos q ξ)) (h.weights i).1

def ModeEstimate (d : Dim) (C : ℝ) : Prop :=
  ∀ (q : Space d) (u : Orbitals d), u.IsState → ∀ S : Finset ℕ,
    Integrable (fun ξ => symbol q ξ * occupation u S ξ) volume ∧
    (∫ ξ, symbol q ξ * occupation u S ξ) ≤ C * budget u * weight q

lemma trace_kernel {C : ℝ} (hC : ModeEstimate d C) (h : u.IsState) (S : Finset ℕ) (q : Space d) :
    ‖∫ ξ, ∑ i ∈ S, modeKernel u i q ξ‖ ≤ 2*C * budget u * weight q := by
  obtain ⟨hi,he⟩ := hC q u h S
  obtain ⟨hi',he'⟩ := hC (-q) u h S
  have ht : Integrable (fun ξ => symbol (-q) (ξ + q) * occupation u S (ξ + q)) volume :=
    (measurePreserving_add_right volume q).integrable_comp_of_integrable hi'
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) (hi.add ht)
      (Eventually.of_forall fun ξ => finite_kernel h q ξ S)).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add hi ht]
  have hv := integral_add_right_eq_self (μ := volume)
    (fun ξ : Space d => symbol (-q) ξ * occupation u S ξ) q
  rw [weight_neg] at he'
  exact (add_le_add he (hv.trans_le he')).trans_eq (by ring)

theorem finite_bound (d : Dim) : ∃ D : ℝ, 0 < D ∧
    ∀ f : Space d → ℝ, SmoothTest f → ∀ u : Orbitals d, u.IsState → ∀ S : Finset ℕ,
      |∫ x, ∑ i ∈ S, u.ν i * modeCost u i f x| ≤ D * budget u * cost f := by
  obtain ⟨C,hC,he⟩ := weighted_diff d
  refine ⟨2*C,by positivity,fun f hf u h S => ?_⟩
  have hh := finite_match hf h S
  rw [← Real.norm_eq_abs,← Complex.norm_real,← integral_complex_ofReal,hh.eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  unfold cost
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((weight_int hf).const_mul _) (Eventually.of_forall fun q => ?_)
  change ‖four f q * _‖ ≤ 2*C * budget u * (‖four f q‖ * weight q)
  rw [norm_mul,mul_left_comm (2*C * budget u)]
  exact mul_le_mul_of_nonneg_left (trace_kernel he h S q) (norm_nonneg _)

end LocalizationProof

end RoundDrop
