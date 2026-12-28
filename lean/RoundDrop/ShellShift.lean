-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ShellMove
public import RoundDrop.RigidityMagnet

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Metric
open Splice (rim buffer)
namespace Shell
variable {d : Dim} {u : Orbitals d} {w : ℝ} {Q : Window d}

def zone (Q : Window d) (w : ℝ) := cthickening (10*w) (Q.band w)
def shiftedCost (u : Orbitals d) (z x : Space d) := ‖u.magnet (x+z) - u.magnet x‖^2

lemma shift_int (hu : u.IsState) (z : Space d) : Integrable (shiftedCost u z) volume :=
  ((hu.magnet_bound.comp_measurePreserving (measurePreserving_add_right volume z)).sub
    hu.magnet_bound).integrable_norm_pow (p := 2) (by decide)

lemma defect_nn (hu : u.IsState) (A : Set (Space d)) : 0 ≤ u.defect A :=
  integral_nonneg_of_ae (ae_restrict_of_ae hu.defects_integrable.2)

lemma compare (hu : u.IsState) (A : Set (Space d)) :
    (∫ x in A, u.D₂ x + u.D₃ x) ≤ u.defect A := by
  apply integral_mono_ae ((hu.normal_integral.1.add hu.translate_integrable).integrableOn)
    hu.defects_integrable.1.integrableOn
  filter_upwards [ae_restrict_of_ae hu.defect_positive] with x hx
  exact add_le_add (le_add_of_nonneg_left hx) le_rfl

lemma in_zone (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) {x z : Space d} (hx : x ∈ rim Q)
    (hz : ‖z‖ ≤ 4*w) : x + z ∈ zone Q w := by
  obtain ⟨y,hy,hd⟩ := near_band hw hs hx
  refine mem_cthickening_of_dist_le _ _ _ _ hy ?_
  refine (dist_triangle _ x _).trans ?_
  rw [dist_self_add_left]
  linarith

lemma shift_d3 (hu : u.IsState) (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s)
    {z : Space d} (hz : ‖z‖ ≤ 4*w) :
    (∫ x in rim Q, u.D₃ (x+z)) ≤ u.defect (zone Q w) := by
  have hp := measurePreserving_add_right (volume : Measure (Space d)) z
  have hi := hp.integrable_comp_of_integrable hu.translate_integrable
  have he := hp.setIntegral_preimage_emb (Homeomorph.addRight z).measurableEmbedding u.D₃ (zone Q w)
  refine le_trans (b := ∫ x in zone Q w, u.D₃ x) ?_ ?_
  · rw [← he]
    exact setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall fun x => Rigidity.d3_nonneg u _)
      (Eventually.of_forall fun x hx => in_zone hw hs hx hz)
  refine le_trans ?_ (compare hu _)
  exact integral_mono hu.translate_integrable.integrableOn
    (hu.normal_integral.1.add hu.translate_integrable).integrableOn fun x =>
      le_add_of_nonneg_left (tsum_nonneg fun i => mul_nonneg (hu.weights i).1
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))

def smallVol (d : Dim) := volume.real (ball (0 : Space d) (1/4))

lemma small_pos (d : Dim) : 0 < smallVol d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' measure_ball_ne_top

lemma step_d3 (hu : u.IsState) (x y : Space d) (hy : dist y x ≤ 1) :
    ‖u.magnet y - u.magnet x‖^2 ≤ 2/smallVol d * (u.D₃ y + u.D₃ x) := by
  have he := Rigidity.propagate_point hu (u.magnet x) (x := x) (r := 1) (y := y)
    (by norm_num) (mem_ball.mpr (by linarith))
  rw [div_mul_eq_mul_div,le_div_iff₀' (small_pos d)]
  refine he.trans ?_
  linarith only [Rigidity.unit_control hu x]

def factor (d : Dim) (n : ℕ) := 8/smallVol d * (3:ℝ)^n

lemma factor_pos (d : Dim) (n : ℕ) : 0 < factor d n := by
  have := small_pos d
  unfold factor
  positivity

theorem path_cost (hu : u.IsState) (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s)
    {v : Space d} (hv : ‖v‖ ≤ 1) (n : ℕ) (hn : (n : ℝ) ≤ 4*w) :
    (∫ x in rim Q, shiftedCost u ((n:ℝ) • v) x) ≤ factor d n * u.defect (zone Q w) := by
  have hp := small_pos d
  have hd := defect_nn hu (zone Q w)
  induction n with
  | zero =>
    simpa [shiftedCost] using mul_nonneg (factor_pos d 0).le hd
  | succ n ih =>
    have hn' : (n:ℝ) ≤ 4*w := by push_cast at hn; linarith
    let a := (n:ℝ) • v
    let b := ((n+1:ℕ):ℝ) • v
    have hnorm (k : ℕ) : ‖(k:ℝ) • v‖ ≤ k := by
      rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hv
    have ha := shift_d3 hu hw hs ((hnorm n).trans hn')
    have hb := shift_d3 hu hw hs ((hnorm (n+1)).trans hn)
    have hea : Integrable (fun x => u.D₃ (x+a)) volume :=
      (measurePreserving_add_right volume a).integrable_comp_of_integrable hu.translate_integrable
    have heb : Integrable (fun x => u.D₃ (x+b)) volume :=
      (measurePreserving_add_right volume b).integrable_comp_of_integrable hu.translate_integrable
    have hf : Integrable (fun x => u.D₃ (x+b) + u.D₃ (x+a)) volume := heb.add hea
    have hle : (∫ x in rim Q, shiftedCost u b x) ≤ ∫ x in rim Q,
        2 * shiftedCost u a x + 4/smallVol d * (u.D₃ (x+b) + u.D₃ (x+a)) := by
      refine integral_mono (shift_int hu b).integrableOn
        (((shift_int hu a).const_mul 2).add (hf.const_mul _)).integrableOn fun x => ?_
      have he : dist (x+b) (x+a) ≤ 1 := by
        rw [dist_add_left,dist_eq_norm,show b-a = v by unfold a b; push_cast; rw [add_smul,one_smul,add_sub_cancel_left]]
        exact hv
      have h := norm_sub_le_norm_sub_add_norm_sub (u.magnet (x+b)) (u.magnet (x+a)) (u.magnet x)
      unfold shiftedCost
      have ht := step_d3 hu _ _ he
      rw [show 4/smallVol d = 2*(2/smallVol d) by ring,mul_assoc]
      nlinarith only [ht,pow_le_pow_left₀ (norm_nonneg _) h 2,
        sq_nonneg (‖u.magnet (x+b)-u.magnet (x+a)‖-‖u.magnet (x+a)-u.magnet x‖)]
    rw [integral_add (((shift_int hu a).const_mul _).integrableOn) (hf.const_mul _).integrableOn,
      integral_const_mul,integral_const_mul,integral_add heb.integrableOn hea.integrableOn] at hle
    have hx : 8/smallVol d ≤ factor d n :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have heq : factor d (n+1) = factor d n * 3 := by unfold factor; rw [pow_succ,mul_assoc]
    rw [heq]
    apply hle.trans
    unfold a b
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hn') (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (add_le_add hb ha) (show 0 ≤ 4/smallVol d by positivity))).trans ?_
    rw [show 4/smallVol d * (u.defect (zone Q w) + u.defect (zone Q w)) =
        8/smallVol d * u.defect (zone Q w) by ring]
    linarith only [mul_le_mul_of_nonneg_right hx hd]

end Shell

end RoundDrop
