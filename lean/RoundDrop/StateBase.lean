-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Tilt
public import RoundDrop.FacesTrace
public import HubbardRegion.Smooth.Spin

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Orbitals
variable {d : Dim} {u : Orbitals d}

def gradEnergy (u : Orbitals d) (i : ℕ) := ∑ a, ∫ x, ‖u.grad i a x‖ ^ 2

def normal (u : Orbitals d) (i : ℕ) (x : Space d) :=
  ∑ a, ‖u.grad i a x - u.P x (u.grad i a x)‖ ^ 2

lemma IsState.mass_sum (h : u.IsState) : Summable u.ν := by
  refine Summable.of_nonneg_of_le (fun i => (h.weights i).1) (fun i => ?_) h.finite
  exact le_mul_of_one_le_right (h.weights i).1 (le_add_of_nonneg_right
    (Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _))

lemma IsState.grad_sum (h : u.IsState) : Summable (fun i => u.ν i * u.gradEnergy i) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (h.weights i).1
    (Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _)) (fun i => ?_) h.finite
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (h.weights i).1

lemma IsState.occ (h : u.IsState) : NullMeasurableSet u.occupied volume := by
  have hm : AEMeasurable u.rho volume :=
    AEMeasurable.tsum fun i => aemeasurable_const.mul
      ((show MemLp (u.G i) 2 volume from (h.h1 i).1).aemeasurable.norm.pow_const 2)
  exact hm.nullMeasurableSet_preimage measurableSet_Ioi

lemma IsState.measure (h : u.IsState) : volume u.occupied ≠ ⊤ := by
  obtain ⟨R,hR⟩ := h.compact
  refine ne_top_of_le_ne_top (show volume (Metric.closedBall (0 : Space d) R) ≠ ⊤ from measure_closedBall_lt_top.ne) (measure_mono_ae ?_)
  filter_upwards [hR] with x hx
  intro hp
  simpa [Metric.mem_closedBall] using hx hp

lemma IsState.magnet_bound (h : u.IsState) : MemLp u.magnet 2 volume := by
  have hv : IsFiniteMeasure (volume.restrict u.occupied) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.measure.lt_top⟩
  have hi : MemLp (u.occupied.indicator (fun _ => (1:ℝ))) 2 volume :=
    (memLp_indicator_iff_restrict h.occ).mpr (memLp_const 1)
  refine hi.mono' h.measurable ?_
  filter_upwards [h.unit] with x hx
  by_cases hp : x ∈ u.occupied
  · simp [magnet,hp,hx hp]
  simp [magnet,hp]

lemma IsState.pythagoras (h : u.IsState) :
    ∀ᵐ x ∂volume, ∀ v, ‖u.P x v‖^2 + ‖v - u.P x v‖^2 = ‖v‖^2 := by
  filter_upwards [h.unit] with x hx v
  by_cases hp : x ∈ u.occupied
  · simpa only [P,ite_eq_left hp] using Pieces.pauli_contract _ (hx hp) v
  simp [P,hp]

lemma IsState.projected (h : u.IsState) {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    MemLp (fun x => u.P x (v x)) 2 volume := by
  have hm := Smooth.proj_smooth.continuous.measurable.comp_aemeasurable
    (h.measurable.aemeasurable.prodMk hv.aemeasurable)
  have he : (fun x => u.P x (v x)) = u.occupied.indicator (fun x => pauliProject (u.magnet x) (v x)) := by
    funext x
    by_cases hp : x ∈ u.occupied <;> simp [hp,P,magnet]
  refine hv.mono ?_ ?_
  · rw [he]
    exact hm.aestronglyMeasurable.indicator₀ h.occ
  filter_upwards [h.unit] with x hx
  by_cases hp : x ∈ u.occupied
  · simpa only [P,ite_eq_left hp] using SpinFrame.pauliProject_norm_le (hx hp) (v x)
  simp [P,hp]

lemma IsState.normal_int (h : u.IsState) (i : ℕ) : Integrable (u.normal i) volume :=
  integrable_finsetSum _ fun a _ => by
    have hg : MemLp (u.grad i a) 2 volume := ((h.h1 i).2 a).1
    exact (hg.sub (h.projected hg)).integrable_norm_pow (p := 2) (by decide)

lemma IsState.orbital_int (h : u.IsState) (i : ℕ) : Integrable (u.orbital i) volume :=
  integrable_finsetSum _ fun a _ => by
    have hg : MemLp (u.grad i a) 2 volume := ((h.h1 i).2 a).1
    have hp := h.projected hg
    exact (hp.integrable_norm_pow (p := 2) (by decide)).add
      (((hg.sub hp).integrable_norm_pow (p := 2) (by decide)).const_mul _)

lemma IsState.split_cost (h : u.IsState) (i : ℕ) :
    u.orbitalCost i + (1-alpha d) * (∫ x, u.normal i x) = u.gradEnergy i := by
  have hg (a) (_ : a ∈ Finset.univ) :=
    (show MemLp (u.grad i a) 2 volume from ((h.h1 i).2 a).1).integrable_norm_pow (p := 2) (by decide)
  rw [orbitalCost,gradEnergy,← integral_const_mul,← integral_add (h.orbital_int i)
    ((h.normal_int i).const_mul _),← integral_finsetSum _ hg]
  apply integral_congr_ae
  filter_upwards [h.pythagoras] with x hx
  unfold orbital normal
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by dsimp; linarith only [hx (u.grad i a x)]

lemma IsState.normal_sum (h : u.IsState) :
    Summable (fun i => u.ν i * (∫ x, u.normal i x)) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (h.weights i).1
    (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (fun i => ?_) h.grad_sum
  apply mul_le_mul_of_nonneg_left _ (h.weights i).1
  have hg (a) (_ : a ∈ Finset.univ) :=
    (show MemLp (u.grad i a) 2 volume from ((h.h1 i).2 a).1).integrable_norm_pow (p := 2) (by decide)
  rw [gradEnergy,← integral_finsetSum _ hg]
  apply integral_mono_ae (h.normal_int i) (integrable_finsetSum _ hg)
  filter_upwards [h.pythagoras] with x hx
  exact Finset.sum_le_sum fun a _ =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (hx (u.grad i a x))

theorem IsState.trial (h : u.IsState) : u.Trial := by
  refine ⟨h,h.mass_sum,h.measure,?_,fun i _ => h.orbital_int i,?_⟩
  · filter_upwards [h.unit] with x hx hp
    refine ⟨_,SpinFrame.baseSpinor_norm (hx hp),fun v => ?_⟩
    simpa only [P,ite_eq_left hp] using SpinFrame.baseSpinor_pauliProject (hx hp) v
  refine (h.grad_sum.sub (h.normal_sum.mul_left (1-alpha d))).congr fun i => ?_
  change u.ν i * u.gradEnergy i - _ = _
  rw [← h.split_cost i]
  ring

end Orbitals

end RoundDrop
