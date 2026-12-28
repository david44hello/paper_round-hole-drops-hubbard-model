-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.CompletedWall
public import RoundDrop.BoundaryCost

@[expose] public section
noncomputable section
namespace RoundDrop.Completed

open RoundDrop.Faces

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

open Set

variable {ι : Type} [Fintype ι] {c : Layer d} {b s R : ℝ} {q : ι → Tile d} {u : Orbitals d}

lemma on_copy (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R)
    (hu : CoreSum c.core s q u) (i : ι) :
    ∀ᵐ x ∂volume.restrict ((q i).box s),
      charge (repeatLayer c q b u) x = charge c ((q i).coord x) := by
  filter_upwards [ae_restrict_of_ae (hu.inside i), ae_restrict_mem ((q i).measurable_box s)]
    with x h hx
  obtain ⟨hr,hk,_⟩ := h hx
  have hm : x ∈ u.occupied ↔ (q i).coord x ∈ c.core.occupied := by
    simp only [Orbitals.occupied,mem_ofPred_eq,hr]
  have hp := fill_on hc hq hx
  have hn := (congrArg (fun A : Space d →L[ℝ] ℝ => ‖A‖) (hp.fderiv_eq (𝕜 := ℝ))).trans
    ((q i).derivative c.ψ x)
  have hO : x ∈ (repeatLayer c q b u).occupied ↔ (q i).coord x ∈ c.occupied := by
    change (x ∈ u.occupied ∨ fill c q b x ≠ 0) ↔
      ((q i).coord x ∈ c.core.occupied ∨ c.ψ ((q i).coord x) ≠ 0)
    rw [hm, hp.eq_of_nhds]
    rfl
  have he : (repeatLayer c q b u).occupied.indicator (fun _ => (1:ℝ)) x =
      c.occupied.indicator (fun _ => (1:ℝ)) ((q i).coord x) := by
    by_cases hh : x ∈ (repeatLayer c q b u).occupied
    · rw [indicator_of_mem hh, indicator_of_mem (hO.mp hh)]
    rw [indicator_of_notMem hh, indicator_of_notMem (hO.not.mp hh)]
  rw [charge, charge, he]
  simp only [Layer.kineticAt, Layer.rho, repeatLayer, hr, hk, hp.eq_of_nhds, hn,
    Function.comp_apply]

theorem tile_cost (hσ : 0 < sigma d) (hR : 1 ≤ R)
    (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R) (hu : CoreSum c.core s q u) :
    (∫ x in covered s q, charge (repeatLayer c q b u) x) =
      Fintype.card ι * c.energyIn (OptimalBalls.cube d.toNat s) := by
  obtain ⟨_,_,hsub,hbox⟩ := hq.room
  have hi := charge_integrable hσ hR (repeated_cell hc hq hu)
  have ht (i : ι) : IntegrableOn (charge (repeatLayer c q b u)) ((q i).box s) volume :=
    hi.mono_set ((subset_iUnion (fun k => (q k).box s) i).trans (hsub.trans hbox))
  unfold covered
  rw [integral_iUnion_fintype (fun i => (q i).measurable_box s) hq.disjoint ht]
  simp_rw [fun i => (integral_congr_ae (on_copy hc hq hu i)).trans
    ((q i).integral s (charge c))]
  simp [Layer.energyIn,charge]

/-- If a completed constant-phase box had negative energy, a wall cell
containing an array of m^d copies would violate the cell floor. Only a
single exterior wall of order m^(d-1) is required for either phase. -/
theorem bulk (hσ : 0 < sigma d) (hs : 1 ≤ s) (hb : b = 0 ∨ b = 1)
    (hc : Enclosed c s (fun _ => b)) : 0 ≤ c.energyIn (OptimalBalls.cube d.toNat s) := by
  apply bulk_array_limit d.toNat (by cases d <;> decide) _
    (2 * (8*s)^(d.toNat-1) * ceiling d)
  intro m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hR : (1:ℝ) ≤ 4*s*m := by nlinarith
  have hq := packed d hs hm hb
  obtain ⟨u,hu⟩ := cores hc hq
  have hi := charge_integrable hσ hR (repeated_cell hc hq hu)
  have he := cell_positive hσ hR (repeated_cell hc hq hu)
  have ht := tile_cost hσ hR hc hq hu
  have ho := outside_cost hσ hR hc hq hu
  obtain ⟨_,_,ha,hb'⟩ := hq.room
  rw [setIntegral_sdiff (measurable_covered _ _) hi (ha.trans hb'), ht] at ho
  have hn : (Fintype.card (Index d m) : ℝ) = (m:ℝ)^d.toNat := by
    simp [Index]
  rw [hn, show 2*(4*s*m) = 8*s*m by ring, mul_pow (8*s)] at ho
  unfold Layer.energyIn at he
  unfold charge at ho
  linarith only [he,ho]

end RoundDrop.Completed
