-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ShellShift

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Metric
open Splice (rim)
namespace Shell
variable {d : Dim} {u : Orbitals d} {w : ℝ} {Q : Window d} {n : ℕ}

def layer (Q : Window d) (n : ℕ) :=
  {x | 2*(n:ℝ)+1 ≤ Q.depth x ∧ Q.depth x ≤ 2*n+2}

def jump (Q : Window d) (v : Directions d) (n : ℕ) :=
  (2*(n:ℝ)+2) • direction Q v

lemma layer_meas (Q : Window d) (n : ℕ) : MeasurableSet (layer Q n) :=
  (depth_lip Q).continuous.measurable measurableSet_Icc

lemma target_meas (Q : Window d) (e : Exterior) : MeasurableSet (Q.target e) := by
  cases e with
  | full => exact MeasurableSet.univ
  | empty => exact MeasurableSet.empty
  | half =>
    apply measurableSet_lt _ measurable_const
    unfold Window.height Window.coord
    fun_prop

lemma band_finite (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) : volume (Q.band w) ≠ ⊤ := by
  apply measure_ne_top_of_subset _ (box_ne Q (show 0 ≤ Q.s by linarith [room hw hs]))
  intro x hx
  exact in_box (sub_pos.mp hx.1)

lemma reaches (hn : n < ⌊w⌋₊) : 2*(n:ℝ)+2 ≤ 2*w := by
  have hp : 0 ≤ w := (Nat.floor_pos.mp (Nat.zero_lt_of_lt hn)).trans' zero_le_one
  have he : (n:ℝ)+1 ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast hn
  linarith [Nat.floor_le hp]

lemma layer_in (hw : 1 ≤ w) (hn : n < ⌊w⌋₊) (Q : Window d) :
    layer Q n ⊆ Q.band w := by
  rintro x ⟨h₁,h₂⟩
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],by linarith [reaches hn]⟩

lemma hits (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (hn : n < ⌊w⌋₊) (e : Exterior)
    {x : Space d} (hx : x ∈ rim Q) :
    x + jump Q (inward Q x) n ∈ layer Q n ∧
      (x + jump Q (inward Q x) n ∈ Q.target e ↔ x ∈ Q.target e) := by
  have ht : 2*(n:ℝ)+2 < Q.s/2 := by linarith [reaches hn,room hw hs]
  refine ⟨?_,same_target e (by positivity) ht x⟩
  have he := travel hx (by positivity) ht
  unfold jump layer
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

lemma total_layers (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s)
    {A : Set (Space d)} (hA : NullMeasurableSet A volume) :
    (∑ n ∈ Finset.range ⌊w⌋₊, volume.real (layer Q n ∩ A)) ≤ volume.real (Q.band w ∩ A) := by
  let D := fun n => layer Q n ∩ A
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases lt_or_gt_of_ne hij with h|h
    · have hm : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith [hx.1.2,hy.1.1]
    · have hm : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith [hy.1.2,hx.1.1]
  have hsub (i) (hi : i ∈ Finset.range ⌊w⌋₊) : D i ⊆ Q.band w ∩ A :=
    fun _ hx => ⟨layer_in hw (Finset.mem_range.mp hi) Q hx.1,hx.2⟩
  have hv : volume (Q.band w ∩ A) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left (band_finite hw hs)
  have e := measureReal_biUnion_finset₀ (μ := volume) (s := Finset.range ⌊w⌋₊) (f := D)
    (fun i _ j _ hij => (hd hij).aedisjoint)
    (fun i _ => (layer_meas Q i).nullMeasurableSet.inter hA)
    (fun i hi => measure_ne_top_of_subset (hsub i hi) hv)
  exact e.symm.trans_le (measureReal_mono (Set.iUnion₂_subset hsub) hv)

lemma jump_cost (h : u.IsState) (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (hn : n < ⌊w⌋₊)
    (v : Directions d) :
    (∫ x in rim Q, shiftedCost u (jump Q v n) x) ≤ factor d (4*⌊w⌋₊) * u.defect (zone Q w) := by
  have hp : ‖(1/2:ℝ) • direction Q v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [step_norm Q v]
  have hz : jump Q v n = ((↑(4*(n+1) : ℕ)):ℝ) • ((1/2:ℝ) • direction Q v) := by
    rw [jump,smul_smul]
    congr 1
    push_cast
    ring
  have hm : 4*(n+1) ≤ 4*⌊w⌋₊ := by omega
  have ht : ((↑(4*(n+1) : ℕ)):ℝ) ≤ 4*w := by push_cast; linarith [reaches hn]
  rw [hz]
  refine (path_cost h hw hs hp _ ht).trans (mul_le_mul_of_nonneg_right ?_ (defect_nn h _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm)
    (div_nonneg (by norm_num) (small_pos d).le)

end Shell

end RoundDrop
