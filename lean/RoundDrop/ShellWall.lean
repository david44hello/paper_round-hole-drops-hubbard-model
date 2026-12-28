-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ShellArea

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Metric
open Blowup (rad coord_le_rad)
open Splice (wallZone)
namespace Shell
variable {d : Dim} {Q : Window d} {w s : ℝ}

def strip (Q : Window d) (s : ℝ) :=
  {x | ∀ i, |Q.coord x i| ≤ if i = firstAxis d then 1 else s}

lemma strip_meas (Q : Window d) (s : ℝ) : MeasurableSet (strip Q s) := by
  simp only [strip,Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
  unfold Window.coord
  fun_prop

lemma strip_volume (Q : Window d) (hs : 0 < s) :
    volume (strip Q s) = ENNReal.ofReal (2 * (2*s)^(d.toNat-1)) := by
  have hh := Blowup.slab_volume (Blowup.resize Q s) hs (Real.sqrt s⁻¹)
  have he : (Real.sqrt s⁻¹)^2 * s = 1 := by rw [Real.sq_sqrt (by positivity),inv_mul_cancel₀ hs.ne']
  simp only [Blowup.slab,Blowup.resize,Window.coord, mul_assoc 2, he,mul_one] at hh
  rw [show 2 * (Real.sqrt s⁻¹)^2 * s = 2 by rw [mul_assoc,he,mul_one]] at hh
  exact hh

lemma in_strip (hw : 1 ≤ w) (Q : Window d) (hs : 32*w^2 ≤ Q.s) :
    wallZone Q w ⊆ strip Q (Q.s + 4*w) \ strip Q (Q.s - 4*w) := by
  rintro x ⟨ha,hb,hc,hd⟩
  change -4*w < Q.depth x at ha
  rw [depth] at ha hb
  constructor
  · intro i
    split
    · next hi => subst i; exact abs_le.mpr ⟨hc,hd.trans zero_le_one⟩
    exact (coord_le_rad _ _ _).trans (by linarith)
  · intro hx
    have : Nonempty (Fin d.toNat) := ⟨firstAxis d⟩
    have hh : rad Q x ≤ max 1 (Q.s - 4*w) := by
      refine ciSup_le fun i => (hx i).trans ?_
      split <;> simp
    have hh₀ := room hw hs
    by_cases hp : 1 ≤ Q.s - 4*w
    · rw [max_eq_right hp] at hh
      linarith
    rw [max_eq_left (not_le.mp hp).le] at hh
    linarith

lemma strip_delta (d : Dim) (hw : 1 ≤ w) (hs : 32*w^2 ≤ s) :
    2*(2*(s+4*w))^(d.toNat-1) - 2*(2*(s-4*w))^(d.toNat-1) ≤ 8*(s^(d.toNat-1)/w) := by
  have hp : 0 < w := by linarith
  rw [← mul_div_assoc,le_div_iff₀ hp]
  cases d
  · norm_num [Dim.toNat]
    nlinarith
  · norm_num [Dim.toNat]
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ s by linarith [room hw hs]),sq_nonneg s]

theorem wall (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) :
    volume.real (wallZone Q w) ≤ 8*(Q.s^(d.toNat-1)/w) := by
  have hp : 0 < Q.s + 4*w := by linarith [room hw hs]
  have hn : 0 < Q.s - 4*w := by linarith [room hw hs]
  have ht : strip Q (Q.s - 4*w) ⊆ strip Q (Q.s + 4*w) := by
    intro x hx i
    refine (hx i).trans ?_
    split <;> linarith
  have hfin : volume (strip Q (Q.s+4*w)) ≠ ⊤ := by
    rw [strip_volume Q hp]
    exact ENNReal.ofReal_ne_top
  refine (measureReal_mono (in_strip hw Q hs) (measure_ne_top_of_subset Set.sdiff_subset hfin)).trans ?_
  rw [measureReal_sdiff ht (strip_meas Q _) hfin,measureReal_def,measureReal_def,strip_volume Q hp,
    strip_volume Q hn,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  exact strip_delta d hw hs

end Shell

end RoundDrop
