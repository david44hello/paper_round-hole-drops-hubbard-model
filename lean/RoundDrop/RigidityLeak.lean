-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigiditySpin
public import RoundDrop.RigidityClosure

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals
open SpinFrame

variable {d : Dim} {u : Orbitals d} {p : Direction} {z : Spinor}

def err (u : Orbitals d) (p : Direction) (t : Space d) := ‖u.magnet t - p‖^2

lemma err_bound (h : u.IsState) (hp : ‖p‖ ≤ 1) : ∀ᵐ t ∂volume, err u p t ≤ 4 := by
  filter_upwards [h.unit] with t ht
  have hm : ‖u.magnet t‖ ≤ 1 := by
    by_cases ho : t ∈ u.occupied <;> simp [magnet,ho,ht]
  have hb := (norm_sub_le (u.magnet t) p).trans (add_le_add hm hp)
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by norm_num)

lemma err_int (h : u.IsState) (p : Direction) (x : Space d) (r : ℝ) :
    IntegrableOn (err u p) (Metric.ball x r) volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  exact ((h.magnet_bound.restrict _).sub (memLp_const p)).integrable_norm_pow (p := 2) (by decide)

def leak (u : Orbitals d) (p : Direction) (x : Space d) :=
  ∫ t, ‖lowKernel (x-t)‖^2 * err u p t

lemma leak_int (h : u.IsState) (hp : ‖p‖ ≤ 1) (x : Space d) :
    Integrable (fun t => ‖lowKernel (x-t)‖^2 * err u p t) volume := by
  have hi := (low_kernel_test x).1.integrable_norm_pow (p := 2) (by decide)
  refine (hi.mul_const 4).mono' (hi.aestronglyMeasurable.mul
    ((h.measurable.sub aestronglyMeasurable_const).norm.pow 2)) ?_
  filter_upwards [err_bound h hp] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (show 0 ≤ err u p t from sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

lemma response_le (h : u.IsState) (hp : ‖p‖ ≤ 1)
    (hz : ‖z‖ = 1) (hc : p = 0 ∨ pauliProject p z = 0) (x : Space d) :
    ‖response h (row z x (L d))‖^2 ≤ leak u p x := by
  let v : Wave d := 𝓕⁻ (row z x (L d))
  change ‖analyze h v‖^2 ≤ _
  rw [analyze_sq]
  refine (projected_bound h v).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) (leak_int h hp x) ?_)
  filter_upwards [backward_low x z,h.unit] with t he ht
  change ‖u.P t ((𝓕⁻ (row z x (L d)) : Wave d) t)‖^2 ≤ _
  rw [he]
  by_cases ho : t ∈ u.occupied
  · rw [P,ite_eq_left ho,pauliProject_smul,norm_smul,mul_pow,RCLike.norm_conj,
      err,magnet,Set.indicator_of_mem ho]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rcases hc with rfl|hc
    · rw [sub_zero,ht ho,← hz]
      exact pow_le_pow_left₀ (norm_nonneg _) (pauliProject_norm_le (ht ho) z) 2
    have hh := pauliProject_sub_norm_sq (u.spin t) p z
    rw [hc,sub_zero,hz,one_pow,mul_one] at hh
    linarith [sq_nonneg ‖u.spin t - p‖]
  rw [P,ite_eq_right ho,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma missing_le (h : u.IsState) (hp : ‖p‖ = 1) (x : Space d) :
    ‖row (spin p) x (L d)‖^2 - (∫ t in u.occupied, ‖lowKernel (x-t)‖^2) ≤ leak u p x := by
  have he : ‖row (spin p) x (L d)‖^2 = ∫ t, ‖lowKernel (x-t)‖^2 := by
    rw [← (Lp.fourierTransformₗᵢ (Space d) Spinor).symm.norm_map (row (spin p) x (L d))]
    change ‖(𝓕⁻ (row (spin p) x (L d)) : Wave d)‖^2 = _
    rw [wave_norm (backward_low x (spin p))]
    simp only [norm_smul,spin_unit hp,mul_one,RCLike.norm_conj]
  have hi := (low_kernel_test x).1.integrable_norm_pow (p := 2) (by decide)
  rw [he, ← integral_indicator₀ h.occ, ← integral_sub hi (hi.indicator₀ h.occ)]
  apply integral_mono_ae (hi.sub (hi.indicator₀ h.occ)) (leak_int h hp.le x)
  filter_upwards with t
  by_cases ho : t ∈ u.occupied
  · rw [Pi.sub_apply,Set.indicator_of_mem ho,sub_self]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  simp [ho,err,magnet,hp]

lemma D₁_le (h : u.IsState) : ∀ᵐ t ∂volume, u.D₁ t ≤ u.defects t := by
  filter_upwards with t
  exact (le_add_of_nonneg_right (show 0 ≤ u.D₂ t from tsum_nonneg fun i =>
    mul_nonneg (h.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans
      (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))

/-- The two spin responses add up to the trace charged by the low
kernel. The Pauli estimate controls the unwanted spin channel. -/
theorem holes_le (h : u.IsState) (hp : ‖p‖ = 1) :
    ∀ᵐ x ∂volume, ‖holes h (row (spin p) x (L d))‖^2 ≤ u.defects x + 2 * leak u p x := by
  filter_upwards [response_pay h hp,D₁_le h] with x hx hd
  rw [holes_sq]
  have hq : 0 ≤ ∑' i, u.ν i * u.frequencyDensity high i x :=
    tsum_nonneg fun i => mul_nonneg (h.weights i).1 (u.frequency_nonneg _ i x)
  unfold D₁ at hd
  linarith only [hx,hd,hq,missing_le h hp x,
    response_le h hp.le (spin_unit (spin_neg hp)) (Or.inr (anti_fix hp)) x]

end Rigidity
end RoundDrop
