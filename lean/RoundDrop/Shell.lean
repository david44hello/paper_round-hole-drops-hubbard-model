-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ShellMismatch
public import RoundDrop.ShellWall
public import RoundDrop.ShellKinetic

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Splice (rim shell buffer)
open Metric
namespace Shell
variable {d : Dim} {u : Orbitals d} {w : ℝ} {Q : Window d}

lemma cost_rim (hu : u.IsState) (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (e : Exterior) :
    volume.real (rim Q ∩ missing Q u e) ≤
      54*(volume.real (Q.band w ∩ missing Q u e) / w) +
        27 * factor d (4*⌊w⌋₊) * u.defect (zone Q w) := by
  have hh := Finset.sum_le_sum (s := Finset.range ⌊w⌋₊)
    (fun i hi => charge_layer hu hw hs (Finset.mem_range.mp hi) e)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,nsmul_eq_mul] at hh
  have he := total_layers hw hs (missing_meas hu Q e)
  have hn : 1 ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hw
  have hp : 0 < (⌊w⌋₊ : ℝ) := by linarith
  have hr : w ≤ 2*(⌊w⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one w]
  let V := volume.real (Q.band w ∩ missing Q u e)
  have hb : 27*V ≤ (⌊w⌋₊ : ℝ) * (54*(V/w)) := by
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < w)]
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ V from measureReal_nonneg)]
  apply le_of_mul_le_mul_left _ hp
  refine hh.trans ?_
  unfold V at hb
  linarith only [hb,he]

lemma cost_defect (hu : u.IsState) (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) :
    (∫ x in buffer Q w, u.D₂ x + u.D₃ x) ≤ u.defect (zone Q w) :=
  (compare hu _).trans (setIntegral_mono_set hu.defects_integrable.1.integrableOn
    (ae_restrict_of_ae hu.defects_integrable.2) (Eventually.of_forall (buffer_near hw hs)))

lemma cost_area (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) :
    volume.real (shell Q w) / w^2 ≤ 512 * (Q.s^(d.toNat-1) / w) := by
  have hp : 0 < w := by linarith
  refine (div_le_div_of_nonneg_right (area hw hs) (sq_nonneg _)).trans_eq ?_
  field_simp

/-- The disjoint slices charge all possible mismatches at the boundary.
The constant multiplying the first two costs is uniform in the width. -/
theorem geometry (d : Dim) : Splice.Geometry d := by
  intro K hK θ C₀ hC
  let X := 512*C₀ / volume.real (ball (0 : Space d) 1)
  have hv := unit_volume_pos d
  have hx : 0 < X := by unfold X; positivity
  refine ⟨512+X,by positivity,fun w hw => ?_⟩
  have hp : 0 < w := by linarith
  let T := factor d (4*⌊w⌋₊)
  have ht : 0 < T := factor_pos d _
  have hk := hK w hw
  refine ⟨K w+T,10*w,32*w^2,by positivity,by positivity,by nlinarith,fun Q e u hs hu => ?_⟩
  have hpos : 0 < Q.s := by linarith [room hw hs]
  let A := Q.s^(d.toNat-1)/w
  let V := volume.real (Q.band w ∩ missing Q u e)/w
  let Z := u.defect (zone Q w)
  have ha : 0 ≤ A := by unfold A; positivity
  have hV : 0 ≤ V := div_nonneg measureReal_nonneg hp.le
  have hz : 0 ≤ Z := defect_nn hu.1 _
  have h₁ := mul_nonneg hx.le (show 0 ≤ A + V + (K w + T)*Z by positivity)
  have h₂ := mul_nonneg hx.le (show 0 ≤ V + (K w + T)*Z by positivity)
  have h₃ := mul_nonneg hk.le hz
  have h₄ := mul_nonneg ht.le hz
  change Splice.Charges Q e u w (K w) ((512+X)*(A + V + (K w + T)*Z))
  refine ⟨(cost_area hw hs).trans ?_,(kinetic hw hs hu.1 hu.2.2 hC).trans ?_,
    (cost_rim hu.1 hw hs e).trans ?_,fun _ => (wall hw hs).trans ?_,
    (mul_le_mul_of_nonneg_left (cost_defect hu.1 hw hs) hk.le).trans ?_⟩
  · change 512*A ≤ _
    linarith only [h₁,hV,h₃,h₄]
  · change X*A ≤ _
    linarith only [h₂,ha,hV,h₃,h₄]
  · change 54*V+27*T*Z ≤ _
    linarith only [h₁,ha,hV,h₃,h₄]
  · change 8*A ≤ _
    linarith only [h₁,ha,hV,h₃,h₄]
  · change K w*Z ≤ _
    linarith only [h₁,ha,hV,h₃,h₄]

end Shell

end RoundDrop
