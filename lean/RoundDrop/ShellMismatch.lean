-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ShellSlices

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Metric
open Splice (rim)
open scoped Classical
namespace Shell
variable {d : Dim} {u : Orbitals d} {w : ℝ} {Q : Window d} {n : ℕ}

def missing (Q : Window d) (u : Orbitals d) (e : Exterior) :=
  symmDiff u.occupied (Q.target e)

lemma missing_meas (hu : u.IsState) (Q : Window d) (e : Exterior) :
    NullMeasurableSet (missing Q u e) volume :=
  hu.occ.symmDiff (target_meas Q e).nullMeasurableSet

def pay (Q : Window d) (u : Orbitals d) (e : Exterior) (n : ℕ) (z : Space d) (x : Space d) :=
  (layer Q n ∩ missing Q u e).indicator (fun _ => (1:ℝ)) (x+z) +
    (rim Q).indicator (shiftedCost u z) x

lemma pay_nonneg (Q : Window d) (u : Orbitals d) (e : Exterior) (n : ℕ) (z x : Space d) :
    0 ≤ pay Q u e n z x :=
  add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)

lemma pay_cost (hu : u.IsState) (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (hn : n < ⌊w⌋₊) (e : Exterior)
    (v : Directions d) :
    Integrable (pay Q u e n (jump Q v n)) volume ∧
    (∫ x, pay Q u e n (jump Q v n) x) ≤ volume.real (layer Q n ∩ missing Q u e) +
      factor d (4*⌊w⌋₊) * u.defect (zone Q w) := by
  let D := layer Q n ∩ missing Q u e
  let z := jump Q v n
  have hd : NullMeasurableSet D volume :=
    (layer_meas Q n).nullMeasurableSet.inter (missing_meas hu Q e)
  have hv : volume D ≠ ⊤ := measure_ne_top_of_subset
    (Set.inter_subset_left.trans (layer_in hw hn Q)) (band_finite hw hs)
  have hi : Integrable (D.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ hd).mpr (integrableOn_const hv)
  have hj : Integrable (fun x => D.indicator (fun _ => (1:ℝ)) (x+z)) volume :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable hi
  have hk := (shift_int hu z).indicator (rim_meas Q)
  refine ⟨hj.add hk,?_⟩
  unfold pay
  rw [integral_add hj hk,integral_add_right_eq_self,integral_indicator₀ hd,setIntegral_const,
    smul_eq_mul,mul_one,integral_indicator (rim_meas Q)]
  exact add_le_add le_rfl (jump_cost hu hw hs hn v)

lemma magnet_jump {x y : Space d} (hx : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (hy : y ∈ u.occupied → ‖u.spin y‖ = 1)
    (hm : ¬ (x ∈ u.occupied ↔ y ∈ u.occupied)) :
    ‖u.magnet y - u.magnet x‖^2 = 1 := by
  by_cases h : x ∈ u.occupied
  · have h' : y ∉ u.occupied := fun ht => hm (iff_of_true h ht)
    simp [Orbitals.magnet,h,h',hx h]
  have h' : y ∈ u.occupied := by_contra fun ht => hm (iff_of_false h ht)
  simp [Orbitals.magnet,h,h',hy h']

lemma charge_point (hu : u.IsState) (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s)
    (hn : n < ⌊w⌋₊) (e : Exterior) :
    ∀ᵐ x ∂volume, (rim Q ∩ missing Q u e).indicator (fun _ => (1:ℝ)) x ≤
      ∑ v : Directions d, pay Q u e n (jump Q v n) x := by
  have ha := ae_all_iff.mpr fun v : Directions d =>
    (measurePreserving_add_right volume (jump Q v n)).quasiMeasurePreserving.ae hu.unit
  filter_upwards [ha,hu.unit] with x hx hx'
  let v := inward Q x
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => pay Q u e n (jump Q j n) x)
    (fun _ _ => pay_nonneg _ _ _ _ _ _) (Finset.mem_univ v))
  by_cases hm : x ∈ rim Q ∩ missing Q u e
  · obtain ⟨hl,ht⟩ := hits hw hs hn e hm.1
    rw [Set.indicator_of_mem hm,pay,Set.indicator_of_mem hm.1]
    by_cases hd : x + jump Q v n ∈ missing Q u e
    · rw [Set.indicator_of_mem (show x + jump Q v n ∈ layer Q n ∩ missing Q u e from ⟨hl,hd⟩)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hne : ¬ (x ∈ u.occupied ↔ x + jump Q v n ∈ u.occupied) := by
      intro hh
      apply hd
      have ht' : x + jump Q v n ∈ Q.target e ↔ x ∈ Q.target e := ht
      simpa only [missing,Set.mem_symmDiff,ht',← hh] using hm.2
    rw [shiftedCost,magnet_jump hx' (hx v) hne]
    exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [Set.indicator_of_notMem hm]
  exact pay_nonneg _ _ _ _ _ _

lemma charge_layer (hu : u.IsState) (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s)
    (hn : n < ⌊w⌋₊) (e : Exterior) :
    volume.real (rim Q ∩ missing Q u e) ≤
      27 * (volume.real (layer Q n ∩ missing Q u e) +
        factor d (4*⌊w⌋₊) * u.defect (zone Q w)) := by
  have hi := fun (v : Directions d) (_ : v ∈ Finset.univ) => (pay_cost hu hw hs hn e v).1
  have hm := integral_mono_of_nonneg
    (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (integrable_finsetSum _ hi) (charge_point hu hw hs hn e)
  rw [integral_indicator₀ ((rim_meas Q).nullMeasurableSet.inter (missing_meas hu Q e)),
    setIntegral_const,smul_eq_mul,mul_one,integral_finsetSum _ hi] at hm
  refine hm.trans ((Finset.sum_le_sum fun v _ => (pay_cost hu hw hs hn e v).2).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_
    (add_nonneg measureReal_nonneg (mul_nonneg (factor_pos d _).le (defect_nn hu _)))
  cases d <;> norm_num [Directions,Dim.toNat,Fintype.card_fun]

end Shell

end RoundDrop
