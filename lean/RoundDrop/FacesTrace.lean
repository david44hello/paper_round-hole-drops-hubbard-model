-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Subfamily

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Orbitals

variable {d : Dim} {u : Orbitals d}

lemma positive_series {F : ℕ → Space d → ℝ}
    (hn : ∀ i x, 0 ≤ F i x) (hi : ∀ i, Integrable (F i) volume)
    (hs : Summable (fun i => ∫ x, F i x)) :
    Integrable (fun x => ∑' i, F i x) volume ∧
      (∫ x, ∑' i, F i x) = ∑' i, ∫ x, F i x := by
  have he := (integral_tsum_of_summable_integral_norm hi
    (by simpa only [Real.norm_of_nonneg (hn _ _)] using hs)).symm
  refine ⟨?_, he⟩
  by_contra h
  have hz := (integral_undef h).symm.trans he
  have hall : ∀ᵐ x ∂volume, ∀ i, F i x = 0 := by
    refine ae_all_iff.mpr fun i => (integral_eq_zero_iff_of_nonneg (hn i) (hi i)).mp ?_
    exact le_antisymm ((hs.le_tsum i (fun j _ => integral_nonneg (hn j))).trans_eq hz.symm)
      (integral_nonneg (hn i))
  apply h
  apply (integrable_zero (Space d) ℝ volume).congr
  filter_upwards [hall] with x hx
  simp [hx]

lemma IsState.density_nonneg (hu : u.IsState) (x : Space d) : 0 ≤ u.rho x :=
  tsum_nonneg fun i => mul_nonneg (hu.weights i).1 (sq_nonneg _)

lemma Trial.density_integral (ht : u.Trial) :
    Integrable u.rho volume ∧ (∫ x, u.rho x) = u.trace := by
  let F (i : ℕ) (x : Space d) := u.ν i * ‖u.G i x‖ ^ 2
  have hi (i : ℕ) : Integrable (F i) volume :=
    ((ht.state.h1 i).1.integrable_norm_pow (p := 2) (by decide)).const_mul _
  have hF : (fun i => ∫ x, F i x) = u.ν := by
    funext i
    unfold F
    rw [integral_const_mul]
    rcases (ht.state.weights i).1.eq_or_lt with h|h
    · simp [← h]
    have hh := integral_re (Ortho.pairing (ht.state.h1 i).1 (ht.state.h1 i).1)
    change (∫ x, RCLike.re ⟪u.G i x, u.G i x⟫_ℂ) =
      RCLike.re (∫ x, ⟪u.G i x, u.G i x⟫_ℂ) at hh
    rw [ht.state.gram i i h h, ite_eq_left rfl] at hh
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re, Complex.one_re] at hh
    rw [hh, mul_one]
  have hp := positive_series (fun i _ => mul_nonneg (ht.state.weights i).1 (sq_nonneg _))
    hi (by rw [hF]; exact ht.mass)
  rw [hF] at hp
  exact hp

lemma Trial.kinetic_integral (ht : u.Trial) :
    Integrable u.kineticAt volume ∧
      (∫ x, u.kineticAt x) = ∑' i, u.ν i * u.orbitalCost i := by
  let F (i : ℕ) (x : Space d) := u.ν i * u.orbital i x
  have hi (i : ℕ) : Integrable (F i) volume := by
    rcases (ht.state.weights i).1.eq_or_lt with h|h
    · simp [F, ← h]
    exact (ht.costInt i h).const_mul _
  have hF : (fun i => ∫ x, F i x) = fun i => u.ν i * u.orbitalCost i := by
    funext i
    exact integral_const_mul _ _
  have hp := positive_series (fun i x => mul_nonneg (ht.state.weights i).1 (u.orbital_nonneg i x))
    hi (by rw [hF]; exact ht.total)
  rw [hF] at hp
  exact hp

/-- Conversion between the spectral definition used for rounding and the
spatial integral used for disjoint wall replacements. -/
theorem Trial.price_integral (ht : u.Trial) :
    Integrable u.localExcess volume ∧ (∫ x, u.localExcess x) = u.price := by
  obtain ⟨hi,hm⟩ := ht.density_integral
  obtain ⟨hk,he⟩ := ht.kinetic_integral
  have ho : NullMeasurableSet u.occupied volume :=
    nullMeasurableSet_lt aemeasurable_const hi.aemeasurable
  have hv : Integrable (u.occupied.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ ho).mpr (integrableOn_const ht.support)
  have hsub : Integrable (fun x => u.kineticAt x - kappaConst d * u.rho x) volume :=
    hk.sub (hi.const_mul (kappaConst d))
  refine ⟨hsub.add (hv.const_mul (aCost d)), ?_⟩
  unfold localExcess price
  rw [integral_add hsub (hv.const_mul (aCost d)),
    integral_sub hk (hi.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator₀ ho, setIntegral_const, smul_eq_mul, mul_one, he, hm]
  ring

end Orbitals
end RoundDrop
