-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.StateFourier
public import RoundDrop.StateTrace

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
namespace Orbitals
variable {d : Dim} {u : Orbitals d}

def channelEnergy (u : Orbitals d) (g : Space d → ℝ) (i : ℕ) :=
  u.ν i * (∫ x, u.frequencyDensity g i x)

lemma frequency_nonneg (u : Orbitals d) (g : Space d → ℝ) (i : ℕ) (x : Space d) :
    0 ≤ u.frequencyDensity g i x := by
  unfold frequencyDensity
  split <;> [exact sq_nonneg _; exact le_rfl]

lemma IsState.energy_high (h : u.IsState) : Summable (u.channelEnergy high) :=
  Summable.of_nonneg_of_le (fun i => mul_nonneg (h.weights i).1
      (integral_nonneg (u.frequency_nonneg _ _)))
    (fun i => mul_le_mul_of_nonneg_left (h.high_bound i).2.1 (h.weights i).1) h.grad_sum

lemma IsState.energy_low (h : u.IsState) : Summable (u.channelEnergy low) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (h.weights i).1
      (integral_nonneg (u.frequency_nonneg _ _))) (fun i => ?_)
    (h.mass_sum.mul_right (kappaConst d))
  unfold channelEnergy
  rcases (h.weights i).1.eq_or_lt with hi|hi
  · simp [← hi]
  exact mul_le_mul_of_nonneg_left ((h.low_bound i).2.1 hi) hi.le

lemma IsState.channel_difference (h : u.IsState) (i : ℕ) :
    u.channelEnergy high i - u.channelEnergy low i =
      u.ν i * u.gradEnergy i - u.ν i * kappaConst d := by
  unfold channelEnergy
  rcases (h.weights i).1.eq_or_lt with hi|hi
  · simp [← hi]
  obtain ⟨_,_,eh,ih⟩ := h.high_bound i
  obtain ⟨_,_,el,il⟩ := h.low_bound i
  have hg : Integrable (fun ξ => OptimalBalls.kin ξ * ‖hat h i ξ‖^2) volume ∧
      (∫ ξ, OptimalBalls.kin ξ * ‖hat h i ξ‖^2) = u.gradEnergy i :=
    WeakFourier.spectrum_L2 (h.h1 i)
  have hm := (Lp.memLp (hat h i)).integrable_norm_pow (p := 2) (by decide)
  rw [eh,el,← mul_sub,← mul_sub]
  congr 1
  rw [← integral_sub ih il,← hg.2]
  conv_rhs =>
    rhs
    rw [← mul_one (kappaConst d),← h.hat_mass hi,← integral_const_mul]
  rw [← integral_sub hg.1 (hm.const_mul (kappaConst d))]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold channel high low
  rw [Real.sq_sqrt (le_max_right _ _),Real.sq_sqrt (le_max_right _ _),← sub_mul,← sub_mul]
  rcases le_total (OptimalBalls.kin ξ) (kappaConst d) with hle|hle
  · rw [max_eq_right (sub_nonpos.mpr hle),max_eq_left (sub_nonneg.mpr hle)]
    ring
  rw [max_eq_left (sub_nonneg.mpr hle),max_eq_right (sub_nonpos.mpr hle),sub_zero]

lemma IsState.band_integral (h : u.IsState) :
    Integrable u.D₁ volume ∧ (∫ x, u.D₁ x) =
      (∑' i, u.ν i * u.gradEnergy i) - u.trace * kappaConst d + aCost d * volume.real u.occupied := by
  have hc : (∑' i, u.channelEnergy high i) - (∑' i, u.channelEnergy low i) =
      (∑' i, u.ν i * u.gradEnergy i) - u.trace * kappaConst d := by
    unfold trace
    rw [← h.energy_high.tsum_sub h.energy_low,← tsum_mul_right,
      ← h.grad_sum.tsum_sub (h.mass_sum.mul_right _)]
    exact tsum_congr (h.channel_difference)
  obtain ⟨ih,eh⟩ := weighted_integral h (u.frequency_nonneg high) (fun i => (h.high_bound i).1)
    h.energy_high
  obtain ⟨il,el⟩ := weighted_integral h (u.frequency_nonneg low) (fun i => (h.low_bound i).1)
    h.energy_low
  have hk := Kernel.seaTerm_spec (Ω := u.occupied) h.measure (kappaConst d)
  let q := fun x => ∫ y in u.occupied, ‖lowKernel (x-y)‖ ^ 2
  have hq : Integrable q volume := hk.1
  have eq : (∫ x, q x) = aCost d * volume.real u.occupied := by
    rw [← pressure_value]
    exact hk.2
  refine ⟨ih.add (hq.sub il), ?_⟩
  unfold D₁
  rw [integral_add ih (g := fun x => q x - ∑' i, u.ν i * u.frequencyDensity low i x)
    (hq.sub il),integral_sub hq il,eh,el,eq,← hc]
  unfold channelEnergy
  ring

end Orbitals

theorem sum_rule (d : Dim) : SumRule d := by
  intro u h
  obtain ⟨hi,he⟩ := h.band_integral
  obtain ⟨hn,_⟩ := h.normal_integral
  constructor
  · rw [he,← h.normal_split,h.excess_price,Orbitals.price]
    ring
  rw [Orbitals.defect,setIntegral_univ]
  change (∫ x, u.D₁ x + u.D₂ x + u.D₃ x) = _
  rw [integral_add (f := fun x => u.D₁ x + u.D₂ x) (hi.add hn) h.translate_integrable,
    integral_add hi hn]

theorem defects_of_tilt {d : Dim} (ht : TiltedBound d) : ExcessBound d :=
  excess_of_tilted (sum_rule d) ht

end RoundDrop
