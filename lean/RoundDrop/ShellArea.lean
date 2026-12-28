-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceGeometry
public import RoundDrop.FacesBoxes
public import RoundDrop.BlowupShift
public import RoundDrop.BlowupShell

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Metric
open Blowup (rad coord_le_rad rad_lip)
open Splice (shell turnZone rim wallZone buffer)
namespace Shell
variable {d : Dim} {Q : Window d} {w s : ℝ}

def tile (Q : Window d) : Faces.Tile d := ⟨Q.z,Q.U⟩

lemma depth (Q : Window d) (x : Space d) : Q.depth x = Q.s - rad Q x := rfl

lemma depth_lip (Q : Window d) : LipschitzWith 1 Q.depth := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [depth,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm] using (rad_lip Q).dist_le_mul x y

lemma shell_meas (Q : Window d) (w : ℝ) : MeasurableSet (shell Q w) :=
  (depth_lip Q).continuous.measurable measurableSet_Icc

lemma turn_meas (Q : Window d) (w : ℝ) : MeasurableSet (turnZone Q w) :=
  (depth_lip Q).continuous.measurable measurableSet_Icc

lemma rim_meas (Q : Window d) : MeasurableSet (rim Q) :=
  (depth_lip Q).continuous.measurable measurableSet_Icc

lemma room (hw : 1 ≤ w) (hs : 32*w^2 ≤ s) : 8*w < s :=
  lt_of_lt_of_le (by nlinarith) hs

lemma box_ne (Q : Window d) {s : ℝ} (hs : 0 ≤ s) : volume ((tile Q).box s) ≠ ⊤ := by
  rw [(tile Q).volume_box hs]
  exact ENNReal.ofReal_ne_top

lemma in_box {x : Space d} (h : rad Q x < s) : x ∈ (tile Q).box s :=
  fun i => lt_of_le_of_lt (coord_le_rad _ _ i) h

lemma of_box {x : Space d} (h : x ∈ (tile Q).box s) : rad Q x ≤ s := by
  have : Nonempty (Fin d.toNat) := ⟨firstAxis d⟩
  exact ciSup_le fun i => (h i).le

lemma shell_box (hw : 1 ≤ w) (Q : Window d) :
    shell Q w ⊆ (tile Q).box (Q.s + 4*w) \ (tile Q).box (Q.s - 4*w) := by
  rintro x ⟨h₁,h₂⟩
  rw [depth] at h₁ h₂
  exact ⟨in_box (by linarith), fun h => by linarith [of_box h]⟩

lemma shell_ne (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) : volume (shell Q w) ≠ ⊤ :=
  measure_ne_top_of_subset ((shell_box hw Q).trans Set.sdiff_subset)
    (box_ne Q (by linarith [room hw hs]))

lemma power_delta (d : Dim) (hw : 1 ≤ w) (hs : 8*w < s) :
    (2*(s+4*w))^d.toNat - (2*(s-4*w))^d.toNat ≤ 512*w*s^(d.toNat-1) := by
  cases d
  · norm_num [Dim.toNat]
    nlinarith
  · norm_num [Dim.toNat]
    nlinarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs (by linarith) (by decide : 2 ≠ 0))
      (by linarith : 0 < w),mul_pos (by linarith : 0 < w) (sq_pos_of_pos (by linarith : 0 < s))]

theorem area (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) :
    volume.real (shell Q w) ≤ 512*w*Q.s^(d.toNat-1) := by
  have hr := room hw hs
  have hp : 0 ≤ Q.s + 4*w := by linarith
  have hn : 0 ≤ Q.s - 4*w := by linarith
  have hm : (tile Q).box (Q.s - 4*w) ⊆ (tile Q).box (Q.s + 4*w) :=
    fun _ hx i => lt_trans (hx i) (by linarith)
  have hfin := box_ne Q hp
  refine (measureReal_mono (shell_box hw Q) (measure_ne_top_of_subset Set.sdiff_subset hfin)).trans ?_
  rw [measureReal_sdiff hm ((tile Q).measurable_box _) hfin, measureReal_def, measureReal_def,
    (tile Q).volume_box hp, (tile Q).volume_box hn, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  exact power_delta d hw hr

end Shell

end RoundDrop
