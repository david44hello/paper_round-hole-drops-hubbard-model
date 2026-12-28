-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostGram
public import RoundDrop.TiltCostSpin
public import HubbardRegion.Discrete.Transport

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open HubbardRegion.Discrete
open HubbardPlane (sq2)
open scoped Matrix

lemma scale_block (s : ℕ) (f : ℕ → ℝ) :
    scaleAvg 1 s f = blockAverage 1 s f := by
  simp [scaleAvg,blockAverage,div_eq_inv_mul]

namespace Family
variable {j : ℕ} (F : Family d j) {R : ℝ}

def v (i : Fin j) (x : Site d) : Spinor := WithLp.toLp 2 (F.ψ i x)

lemma v_off (i : Fin j) : Off F.Ω (F.v i) := by
  intro x hx
  ext a
  simp [v,F.off i x hx]

def wave (R : ℝ) (i : Fin j) : Space d → Spinor := scaled d R (locate d R) (F.v i)

lemma wave_mem (hr : 0 < R) (i : Fin j) : MemLp (F.wave R i) 2 volume :=
  scaled_mem (mesh_whole d hr) (F.v_off i)

lemma mass_eq (hr : 0 < R) :
    F.sample.mass = ∑ i, (∫ x, ‖F.wave R i x‖^2) := by
  rw [F.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ho : Off F.Ω (fun z => ‖F.v i z‖^2) := fun z hz => by simp [F.v_off i z hz]
  have h := (mesh_whole d hr).scaled_integral ho
  simp only [whole,smul_eq_mul] at h
  rw [wave]
  simp_rw [scaled_norm (mesh_whole d hr)]
  rw [h]
  exact Finset.sum_congr rfl fun x _ => (EuclideanSpace.norm_sq_eq (F.v i x)).symm

def q (x : Site d) (w : Spinor) := F.weight x * ‖w - act (F.proj x) w‖^2

lemma quadratic : Quadratic F.q := by
  intro x t w
  rw [q,q,act_smul,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

/-- y is either direction of a bond of length s. -/
def slope (R : ℝ) (i : Fin j) (s : ℕ) (y : Site d) (x : Space d) :=
  (R / (s:ℝ)) • (F.wave R i (x + offset R y) - F.wave R i x)

lemma slope_mem (hr : 0 < R) (i : Fin j) (s : ℕ) (y : Site d) :
    MemLp (F.slope R i s y) 2 volume := by
  have hh : MemLp (fun x => F.wave R i (x + offset R y)) 2 volume :=
    (F.wave_mem hr i).comp_measurePreserving (measurePreserving_add_right volume (offset R y))
  exact (hh.sub (F.wave_mem hr i)).const_smul (R / (s:ℝ))

lemma slope_integral (hr : 0 < R) (i : Fin j) (s : ℕ) (y : Site d)
    {f : Site d → Spinor → ℝ} (hf : Quadratic f) :
    (∫ x, f (locate d R x) (F.slope R i s y x)) =
      R^2 * ((1 / (s:ℝ)^2) * ∑' x, f x (F.v i (x+y) - F.v i x)) := by
  have ho := hf.off (F.v_off i) y
  have h := (mesh_whole d hr).scaled_integral ho
  simp only [whole,smul_eq_mul] at h
  rw [tsum_eq_sum ho,← h,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [slope,wave,scaled,scaled,locate_add hr,← smul_sub,hf,hf,
    Real.sq_sqrt (by positivity : 0 ≤ R^d.toNat),div_pow]
  ring

def penalty (i : Fin j) (y : Site d) (x : Site d) :=
  sq2 (F.ψ i x) - (star (F.ψ i x) ⬝ᵥ F.signed (x+y) *ᵥ F.ψ i x).re

lemma shifted_penalty (i : Fin j) (y : Site d) :
    coeff d * (∑ x ∈ F.Ω, F.penalty i y x) =
      1/2 * ∑' x, F.q x (F.v i (x + -y) - F.v i x) := by
  have ho : Off F.Ω (F.penalty i y) := fun x hx => by
    simp [penalty,F.off i x hx,HubbardPlane.sq2_zero]
  have hs : (∑' x, F.penalty i y x) = ∑ x ∈ F.Ω, F.penalty i y x := tsum_eq_sum ho
  rw [← hs,← tsum_mul_left,
    ← (Equiv.addRight y).tsum_eq (fun x => F.q x (F.v i (x + -y) - F.v i x)),
    ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right, q, penalty]
  rw [F.normal_identity,EuclideanSpace.norm_sq_eq]
  rfl

def dirCost (R : ℝ) (i : Fin j) (s : ℕ) (y : Site d) :=
  ∫ x, F.q (locate d R x) (F.slope R i s y x)

lemma dirCost_eq (hr : 0 < R) (i : Fin j) (s : ℕ) (y : Site d) :
    F.dirCost R i s (-y) / 2 =
      R^2 * (coeff d * (1 / (s:ℝ)^2 * ∑ x ∈ F.Ω, F.penalty i y x)) := by
  rw [dirCost,F.slope_integral hr i s (-y) F.quadratic,mul_left_comm (coeff d),
    F.shifted_penalty]
  ring

/-- Kinetic energy on the actual interpolants. -/
theorem kinetic_eq (hr : 0 < R) (s₀ : ℕ) :
    F.sample.kinetic R s₀ = ∑ a, blockAverage 1 s₀ fun s =>
      ∑ i, (∫ x, ‖F.slope R i s (step a s) x‖^2) := by
  rw [F.kinetic,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [scale_block,← block_scale]
  refine congrArg (blockAverage 1 s₀) (funext fun s => ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (F.slope_integral hr i s (step a s) (quad_norm _)).symm
  simp only [EuclideanSpace.norm_sq_eq]
  rfl

/-- Both signs of each displacement contribute, with the projection
taken at the base point of the interpolated difference quotient. -/
theorem normal_eq (hr : 0 < R) (s₀ : ℕ) :
    F.sample.normal R s₀ = ∑ a, blockAverage 1 s₀ fun s =>
      ∑ i, (F.dirCost R i s (step a s) / 2 + F.dirCost R i s (-(step a s)) / 2) := by
  rw [F.turn,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [scale_block,← block_scale,← block_scale]
  refine congrArg (blockAverage 1 s₀) (funext fun s => ?_)
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := F.dirCost_eq hr i s (-(step a s))
  rw [neg_neg] at h
  rw [h,F.dirCost_eq hr,← mul_add,← mul_add,← mul_add,← Finset.sum_add_distrib]
  congr 3
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold penalty
  simp only [sub_eq_add_neg]
  ring

end Family
end RoundDrop.TiltCost
