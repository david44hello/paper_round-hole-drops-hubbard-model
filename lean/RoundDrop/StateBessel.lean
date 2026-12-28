-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Bands
public import RoundDrop.LowSpin

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
namespace Orbitals
variable {d : Dim} {u : Orbitals d}

lemma IsState.supported (h : u.IsState) {i : ℕ} (hi : 0 < u.ν i) :
    ∀ᵐ x ∂volume, x ∉ u.occupied → u.G i x = 0 := by
  filter_upwards [h.aligned i hi] with x hx hp
  exact hx.symm.trans (ite_eq_right hp)

lemma IsState.orbital_l1 (h : u.IsState) {i : ℕ} (hi : 0 < u.ν i) :
    Integrable (u.G i) volume := by
  have : IsFiniteMeasure (volume.restrict u.occupied) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.measure.lt_top⟩
  have h2 : MemLp (u.G i) 2 volume := (h.h1 i).1
  refine ((integrable_indicator_iff₀ h.occ).2 ((h2.restrict _).integrable one_le_two)).congr ?_
  filter_upwards [h.supported hi] with x hx
  by_cases hp : x ∈ u.occupied
  · exact Set.indicator_of_mem hp _
  simp [hp,hx hp]

lemma IsState.sum_bound (h : u.IsState) {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ S : Finset ℕ, (∀ i ∈ S, 0 < u.ν i) →
      (∑ i : Fin S.card, a (S.equivFin.symm i).val) ≤ B) :
    (∑' i, u.ν i * a i) ≤ B := by
  refine tsum_le_of_sum_le' hB fun T => ?_
  let S := T.filter fun i => 0 < u.ν i
  specialize hs S (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [Equiv.sum_comp S.equivFin.symm (fun i : S => a i.val),Finset.sum_coe_sort] at hs
  refine le_trans ?_ hs
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact mul_le_of_le_one_left (ha i) (h.weights i).2
  · next hi => rw [le_antisymm (not_lt.mp hi) (h.weights i).1,zero_mul]

/-- Diagonal density in momentum, obtained without choosing an infinite
orthonormal basis for the occupied subspace. -/
lemma IsState.momentum (h : u.IsState) (ξ : Space d) :
    (∑' i, u.ν i * ‖𝓕 (u.G i) ξ‖^2) ≤ volume.real u.occupied := by
  refine h.sum_bound measureReal_nonneg (fun _ => sq_nonneg _) fun S hs => ?_
  exact (momentum_bound (h.trial.competitor hs) ξ).trans
    (ENNReal.toReal_mono h.measure (measure_mono_ae (h.trial.subset hs)))

lemma IsState.scalar_test (h : u.IsState) (g : Space d → ℂ) (hg : MemLp g 2 volume) :
    (∑' i, u.ν i * ‖∫ x, g x • u.G i x‖^2) ≤ ∫ x in u.occupied, ‖g x‖^2 := by
  refine h.sum_bound (integral_nonneg fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    fun S hs => ?_
  have hc := h.trial.competitor hs
  let F := u.extract S
  let b := u.occupied.indicator g
  have he : (∫ x, ‖b x‖^2) = ∫ x in u.occupied, ‖g x‖^2 := by
    rw [← integral_indicator₀ h.occ]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hp : x ∈ u.occupied <;> simp [b,hp]
  have hv (i : Fin S.card) :
      (∫ x, g x • u.G (S.equivFin.symm i).val x) = ∫ x, b x • F.value i x := by
    apply integral_congr_ae
    filter_upwards [h.supported (hs _ (S.equivFin.symm i).property)] with x hx
    by_cases hp : x ∈ u.occupied
    · simp [b,hp,F,extract]
    simp [b,hp,F,extract,hx hp]
  simp_rw [hv]
  exact (low_spin volume F.value (tupleL2 hc) (tupleOrtho hc) (project F)
    (tupleProjectedLp hc) (tupleProjection hc) (tupleTrace hc) b (hg.indicator h.occ)).trans_eq he

end Orbitals

end RoundDrop
