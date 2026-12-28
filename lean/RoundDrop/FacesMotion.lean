-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesDisjoint
public import RoundDrop.FacesRotate

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set

variable {d : Dim}

namespace Tile
variable (t : Tile d) (a : Orbitals d)

def move : Orbitals d where
  ν := a.ν
  G i := a.G i ∘ t.coord
  grad i j x := t.rotate (fun b => a.grad i b (t.coord x)) j
  spin := a.spin ∘ t.coord

lemma move_kinetic (x : Space d) : (t.move a).kineticAt x = a.kineticAt (t.coord x) := by
  apply tsum_congr
  intro i
  exact congrArg (fun z => a.ν i * z) (t.rotate_kinetic a (t.coord x)
    (fun j => a.grad i j (t.coord x)))

lemma move_form (f : Space d → Spinor) : (t.move a).gammaForm f = a.gammaForm (f ∘ t.place) := by
  apply tsum_congr
  intro i
  have he := t.preserves.integral_comp t.chart.measurableEmbedding
    (fun y => ⟪a.G i y,f (t.place y)⟫_ℂ)
  simp only [t.place_coord] at he
  simp only [move,Function.comp_apply,he]

variable {a}

lemma move_state (ha : a.IsState) : (t.move a).IsState := by
  have hH (i : ℕ) : H1 (whole d) ((t.move a).G i) ((t.move a).grad i) := t.rotate_h1 (ha.h1 i)
  refine ⟨ha.weights,hH,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hi hj
    exact (t.preserves.integral_comp t.chart.measurableEmbedding
      (fun y => ⟪a.G i y,a.G j y⟫_ℂ)).trans (ha.gram i j hi hj)
  · have he (i : ℕ) : (t.move a).traceH1 i = a.traceH1 i := by
      have hg (j) : Integrable (fun x => ‖(t.move a).grad i j x‖^2) volume :=
        ((hH i).2 j).1.integrable_norm_pow (p := 2) (by decide)
      have hg' (j) : Integrable (fun x => ‖a.grad i j x‖^2) volume :=
        ((ha.h1 i).2 j).1.integrable_norm_pow (p := 2) (by decide)
      unfold Orbitals.traceH1
      rw [← integral_finsetSum _ (fun j _ => hg j),← integral_finsetSum _ (fun j _ => hg' j)]
      simp only [move,t.rotate_square]
      rw [t.preserves.integral_comp t.chart.measurableEmbedding
        (fun y => ∑ j, ‖a.grad i j y‖^2)]
    rw [funext he]
    exact ha.finite
  · obtain ⟨B,hB⟩ := ha.bounded
    exact ⟨B,t.preserves.quasiMeasurePreserving.ae hB⟩
  · obtain ⟨R,hR⟩ := ha.compact
    refine ⟨R+‖t.p‖,?_⟩
    filter_upwards [t.preserves.quasiMeasurePreserving.ae hR] with x hx ho
    calc
      ‖x‖ = ‖t.U (t.coord x) + t.p‖ := congrArg norm (t.place_coord x).symm
      _ ≤ ‖t.U (t.coord x)‖ + ‖t.p‖ := norm_add_le _ _
      _ ≤ _ := by rw [t.U.norm_map]; exact add_le_add_left (hx ho) _
  · exact ha.measurable.comp_quasiMeasurePreserving t.preserves.quasiMeasurePreserving
  · exact t.preserves.quasiMeasurePreserving.ae ha.unit
  · exact fun i hi => t.preserves.quasiMeasurePreserving.ae (ha.aligned i hi)

end Tile

theorem rigid_motion (d : Dim) : Motion d := by
  intro a ha t
  exact ⟨t.move a,t.move_state ha,fun x => ⟨rfl,t.move_kinetic a x,rfl⟩,t.move_form a⟩

theorem finite_gluing (h : CompactResolution d) : FiniteGluing d :=
  glue (direct_of_motion (rigid_motion d)) h

end Faces

/-- Only the spectral realization of a compact layer remains after the
polytope, spin, derivative and disjoint-sum constructions. -/
theorem faceTrials_of_resolution {d : Dim} (hb : SurfaceOrder d) (h : Faces.CompactResolution d) :
    FaceTrials d :=
  faceTrials_of_gluing hb (Faces.finite_gluing h)

end RoundDrop
