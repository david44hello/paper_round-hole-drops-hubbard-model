-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityMagnet
public import RoundDrop.SpliceInputs

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Metric
namespace Average
variable {d : Dim} {u : Orbitals d} {g : Space d → Direction}

def unitVol (d : Dim) := volume.real (ball (0 : Space d) 1)
def change (u : Orbitals d) (x t : Space d) := ‖u.magnet t - u.magnet x‖
def average (u : Orbitals d) (x : Space d) := ∫ t in ball x 1, change u x t

lemma avg_nonneg (u : Orbitals d) (x : Space d) : 0 ≤ average u x :=
  integral_nonneg fun t => norm_nonneg _

lemma diff_mem (h : u.IsState) (x : Space d) :
    MemLp (change u x) 2 (volume.restrict (ball x 1)) := by
  have : IsFiniteMeasure (volume.restrict (ball x 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  exact ((h.magnet_bound.restrict _).sub (memLp_const (u.magnet x))).norm

lemma cauchy (h : u.IsState) (x : Space d) :
    average u x ^ 2 ≤ unitVol d * u.D₃ x := by
  let μ := (volume : Measure (Space d)).restrict (ball x 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let V := unitVol d
  let m := average u x
  let a := change u x
  have hv : 0 < V := unit_volume_pos d
  have hi : MemLp a 2 μ := diff_mem h x
  have h1 := hi.integrable one_le_two
  have h2 : Integrable (fun t => a t ^ 2) μ := hi.integrable_sq
  have hm : (∫ t, a t ∂μ) = m := rfl
  have ht : μ.real Set.univ = V := by
    rw [measureReal_def,show μ = volume.restrict (ball x 1) from rfl,Measure.restrict_apply_univ]
    simpa [V,unitVol,measureReal_def] using ball_volume_formula x one_pos
  have he : 0 ≤ ∫ t, V^2 * a t ^ 2 - (2 * V * m) * a t + m^2 ∂μ :=
    integral_nonneg fun t => by simp only [Pi.zero_apply]; nlinarith only [sq_nonneg (V*a t-m)]
  have hs : Integrable (fun t => V^2*a t ^ 2 - (2*V*m)*a t) μ :=
    (h2.const_mul _).sub (h1.const_mul _)
  rw [integral_add hs (integrable_const _),integral_sub (h2.const_mul _) (h1.const_mul _),
    integral_const_mul,integral_const_mul,hm,integral_const,smul_eq_mul,ht] at he
  refine le_trans (b := V * ∫ t, a t ^ 2 ∂μ) ?_
    (mul_le_mul_of_nonneg_left (Rigidity.unit_control h x) hv.le)
  change m^2 ≤ _
  apply le_of_mul_le_mul_left _ hv
  linarith only [he]

lemma average_bound (h : u.IsState) (x : Space d) {B : ℝ}
    {b : Space d → ℝ} (hb : ∀ t, ‖b t‖ ≤ B)
    (hz : ∀ t, t ∉ ball x 1 → b t = 0) :
    ‖∫ t, b t • (u.magnet t - u.magnet x)‖ ≤ B * average u x := by
  have : IsFiniteMeasure (volume.restrict (ball x 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x 1)
    (fun t ht => by rw [hz t ht,zero_smul]),average,← integral_const_mul]
  refine norm_integral_le_of_norm_le (((diff_mem h x).integrable one_le_two).const_mul B)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

end Average

end RoundDrop
