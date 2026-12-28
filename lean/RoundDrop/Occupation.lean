-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.LocalLimit
public import OptimalBalls.LocalScale

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open OptimalBalls (kin)
open RoundDrop.Compact
namespace LocalizationProof
variable {d : Dim} {u : Orbitals d}

def occupation (u : Orbitals d) (S : Finset ℕ) (ξ : Space d) :=
  ∑ i ∈ S, u.ν i * ‖𝓕 (u.G i) ξ‖ ^ 2

lemma occupation_nn (h : u.IsState) (S : Finset ℕ) (ξ : Space d) :
    0 ≤ occupation u S ξ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.weights i).1 (sq_nonneg _)

lemma occupation_bound (h : u.IsState) (T : Finset ℕ) (ξ : Space d) :
    occupation u T ξ ≤ volume.real u.occupied := by
  let S := T.filter fun i => 0 < u.ν i
  have hs (i) (hi : i ∈ S) : 0 < u.ν i := (Finset.mem_filter.mp hi).2
  let a (i : ℕ) := ‖𝓕 (u.G i) ξ‖^2
  have hv : (∑ i : Fin S.card, a (S.equivFin.symm i).val) ≤ volume.real u.occupied :=
    (momentum_bound (h.trial.competitor hs) ξ).trans
      (ENNReal.toReal_mono h.measure (measure_mono_ae (h.trial.subset hs)))
  rw [Equiv.sum_comp S.equivFin.symm (fun i : S => a i.val),Finset.sum_coe_sort] at hv
  refine le_trans ?_ hv
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact mul_le_of_le_one_left (sq_nonneg _) (h.weights i).2
  · next hi => rw [le_antisymm (not_lt.mp hi) (h.weights i).1,zero_mul]

lemma coefficient (d : Dim) : 1 ≤ (alpha d)⁻¹ :=
  one_le_inv₀ (alpha_pos d) |>.mpr (alpha_le_one d)

lemma elliptic (h : u.IsState) (i : ℕ) : u.gradEnergy i ≤ (alpha d)⁻¹ * u.orbitalCost i := by
  have hno : (∫ x, u.normal i x) ≤ u.gradEnergy i := by
    have hg (a) (_ : a ∈ Finset.univ) :=
      (show MemLp (u.grad i a) 2 volume from ((h.h1 i).2 a).1).integrable_norm_pow (p := 2) (by decide)
    rw [Orbitals.gradEnergy,← integral_finsetSum _ hg]
    apply integral_mono_ae (h.normal_int i) (integrable_finsetSum _ hg)
    filter_upwards [h.pythagoras] with x hx
    exact Finset.sum_le_sum fun a _ =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (hx (u.grad i a x))
  rw [le_inv_mul_iff₀ (alpha_pos d)]
  linarith only [h.split_cost i,mul_le_mul_of_nonneg_left hno (sub_nonneg.mpr (alpha_le_one d))]

lemma exact_budget (h : u.IsState) :
    budget u = volume.real u.occupied + (u.trace + ∑' i, u.ν i * u.orbitalCost i) := by
  obtain ⟨hi,hv⟩ := h.trial.density_integral
  obtain ⟨hk,he⟩ := h.trial.kinetic_integral
  rw [budget,integral_add hi hk,hv,he]

lemma budget_volume (h : u.IsState) : volume.real u.occupied ≤ budget u := by
  rw [exact_budget h]
  exact le_add_of_nonneg_right (add_nonneg (tsum_nonneg fun i => (h.weights i).1)
    (tsum_nonneg fun i => mul_nonneg (h.weights i).1 (u.orbitalCost_nonneg i)))

lemma budget_positive (h : u.IsState) : 0 ≤ budget u :=
  measureReal_nonneg.trans (budget_volume h)

lemma trace_bound (h : u.IsState) (S : Finset ℕ) :
    (∑ i ∈ S, u.traceH1 i) ≤ (alpha d)⁻¹ * budget u := by
  have h₁ := h.mass_sum.sum_le_tsum S (fun i _ => (h.weights i).1)
  have h₂ := h.trial.total.sum_le_tsum S (fun i _ => mul_nonneg (h.weights i).1 (u.orbitalCost_nonneg i))
  rw [exact_budget h]
  refine le_trans (b := (alpha d)⁻¹ * ((∑ i ∈ S, u.ν i) + ∑ i ∈ S, u.ν i * u.orbitalCost i)) ?_
    (mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans (le_add_of_nonneg_left measureReal_nonneg))
      (zero_le_one.trans (coefficient d)))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change u.ν i * (1 + u.gradEnergy i) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left (elliptic h i) (h.weights i).1,
    mul_le_mul_of_nonneg_left (coefficient d) (h.weights i).1]

lemma weighted_mode (h : u.IsState) (i : ℕ) :
    Integrable (fun ξ => (1 + kin ξ) * (u.ν i * ‖𝓕 (u.G i) ξ‖^2)) volume ∧
    (∫ ξ, (1 + kin ξ) * (u.ν i * ‖𝓕 (u.G i) ξ‖^2)) = u.traceH1 i := by
  rcases (h.weights i).1.eq_or_lt with hi|hi
  · simp [Orbitals.traceH1,← hi]
  have hv : MemLp (u.G i) 2 volume := (h.h1 i).1
  have hm := h.orbital_l1 hi
  obtain ⟨hl,_⟩ := WeakFourier.plancherel hm hv
  have hnorm : (∫ ξ, ‖𝓕 (u.G i) ξ‖^2) = 1 := by
    refine Eq.trans ?_ (h.hat_mass hi)
    apply integral_congr_ae
    filter_upwards [Plancherel.forward_ae hm hv] with ξ hξ
    rw [← hξ]
    rfl
  have hm' := hl.integrable_norm_pow (p := 2) (by decide)
  obtain ⟨hk,he⟩ := WeakFourier.spectrum_of_integrable (h.h1 i) hm
  have eq (ξ : Space d) : (1 + kin ξ) * (u.ν i * ‖𝓕 (u.G i) ξ‖^2) =
      u.ν i * (‖𝓕 (u.G i) ξ‖^2 + (2 * Real.pi * ‖ξ‖)^2 * ‖𝓕 (u.G i) ξ‖^2) := by
    unfold kin
    ring
  simp_rw [eq]
  refine ⟨(hm'.add hk).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hm' hk,hnorm,he]
  rfl

theorem occupation_control (h : u.IsState) (S : Finset ℕ) :
    Integrable (fun ξ => (1 + kin ξ) * occupation u S ξ) volume ∧
    (∫ ξ, (1 + kin ξ) * occupation u S ξ) ≤ (alpha d)⁻¹ * budget u := by
  have ht := fun i (_ : i ∈ S) => (weighted_mode h i).1
  unfold occupation
  simp_rw [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ ht,?_⟩
  rw [integral_finsetSum _ ht]
  exact (Finset.sum_congr rfl fun i _ => (weighted_mode h i).2).trans_le (trace_bound h S)

end LocalizationProof

end RoundDrop
