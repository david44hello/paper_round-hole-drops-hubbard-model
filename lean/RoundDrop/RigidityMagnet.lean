-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityControl

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {u : Orbitals d}

def magnetMass (u : Orbitals d) (p : Direction) (x : Space d) (r : ℝ) :=
  ∫ t in Metric.ball x r, err u p t

lemma magnet_mono (h : u.IsState) (p : Direction) {x y : Space d} {r s : ℝ}
    (hs : Metric.ball y s ⊆ Metric.ball x r) :
    magnetMass u p y s ≤ magnetMass u p x r :=
  setIntegral_mono_set (err_int h p x r) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall hs)

lemma d3_nonneg (u : Orbitals d) (t : Space d) : 0 ≤ u.D₃ t :=
  integral_nonneg fun _ => sq_nonneg _

lemma d3_bound (h : u.IsState) (x : Space d) (r : ℝ) :
    (∫ t in Metric.ball x r, u.D₃ t) ≤ u.defect (Metric.ball x r) := by
  apply integral_mono_ae h.translate_integrable.integrableOn h.defects_integrable.1.integrableOn
  filter_upwards [ae_restrict_of_ae h.defect_positive] with y hy
  exact le_add_of_nonneg_left (add_nonneg hy (tsum_nonneg fun i =>
    mul_nonneg (h.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

lemma unit_control (h : u.IsState) (x : Space d) :
    magnetMass u (u.magnet x) x 1 ≤ u.D₃ x := by
  let Q := {t : Space d | ∀ i, |t i| ≤ 1}
  have hQ : Q ⊆ Metric.closedBall (0 : Space d) (Real.sqrt d.toNat) := by
    intro t ht
    rw [Metric.mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _),
      EuclideanSpace.real_norm_sq_eq]
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i => t i ^ 2)
      (g := fun _ => (1:ℝ)) (fun i _ => by
        simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (ht i) (n := 2))
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hQ))
  have hm := h.magnet_bound.comp_measurePreserving (measurePreserving_add_left volume x)
  have hi : IntegrableOn (fun t => ‖u.magnet (x+t)-u.magnet x‖^2) Q volume :=
    ((hm.restrict Q).sub (memLp_const (u.magnet x))).integrable_norm_pow (p := 2) (by decide)
  have he := shift_ball 0 x 1 (err u (u.magnet x))
  rw [zero_add] at he
  unfold magnetMass
  rw [← he]
  simp only [err,add_comm _ x]
  apply setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
  refine Eventually.of_forall fun t ht i => ?_
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le t i).trans (by simpa using (Metric.mem_ball.mp ht).le)

lemma propagate_point (h : u.IsState) (p : Direction) {x y : Space d} {r : ℝ}
    (hr : 1/2 ≤ r) (hy : y ∈ Metric.ball x (r+1/2)) :
    volume.real (Metric.ball (0 : Space d) (1/4)) * err u p y ≤
      2 * u.D₃ y + 2 * magnetMass u p x r := by
  obtain ⟨b,hb,hb'⟩ := exists_dist_lt_lt (δ := (3:ℝ)/4) (ε := r-1/4)
    (by norm_num) (by linarith) (show dist y x < r-1/4+3/4 by
      rw [Metric.mem_ball] at hy; linarith)
  have h1 : Metric.ball b (1/4) ⊆ Metric.ball y 1 := by
    intro t ht
    rw [Metric.mem_ball] at ht ⊢
    linarith [dist_triangle t b y,dist_comm y b]
  have h2 : Metric.ball b (1/4) ⊆ Metric.ball x r := by
    intro t ht
    rw [Metric.mem_ball] at ht ⊢
    linarith [dist_triangle t b x]
  have ht := (magnet_mono h (u.magnet y) h1).trans (unit_control h y)
  have hu := magnet_mono h p h2
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)))
  unfold magnetMass
  rw [← vol_ball_eq b, ← smul_eq_mul,← setIntegral_const,← integral_const_mul,← integral_const_mul,
    ← integral_add ((err_int h _ _ _).const_mul _) ((err_int h _ _ _).const_mul _)]
  have : IsFiniteMeasure (volume.restrict (Metric.ball b (1/4))) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  apply integral_mono (integrable_const _) (((err_int h _ _ _).const_mul _).add
    ((err_int h _ _ _).const_mul _))
  intro t
  simp only [err]
  have H := sq_add_le (u.magnet y - u.magnet t) (u.magnet t - p)
  rwa [sub_add_sub_cancel,norm_sub_rev (u.magnet y) (u.magnet t)] at H

theorem propagate (h : u.IsState) (p : Direction) (x : Space d) {r : ℝ} (hr : 1/2 ≤ r) :
    volume.real (Metric.ball (0 : Space d) (1/4)) * magnetMass u p x (r+1/2) ≤
      2 * u.defect (Metric.ball x (r+1/2)) +
      volume.real (Metric.ball (0 : Space d) (r+1/2)) * (2 * magnetMass u p x r) := by
  let B := Metric.ball x (r+1/2)
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hi := h.translate_integrable.integrableOn (s := B)
  have hc : IntegrableOn (fun _ => 2*magnetMass u p x r) B volume := integrable_const _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (d3_bound h x (r+1/2))
    (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  rw [magnetMass,← integral_const_mul,← integral_const_mul,← vol_ball_eq x (r+1/2),
    ← smul_eq_mul,← setIntegral_const,← integral_add (hi.const_mul _) hc]
  apply integral_mono_ae ((err_int h p _ _).const_mul _) ((hi.const_mul _).add hc)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht
  exact propagate_point h p hr ht

end Rigidity
end RoundDrop
