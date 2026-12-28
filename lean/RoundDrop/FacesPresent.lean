-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesFrame
public import RoundDrop.FacesCutSea
public import RoundDrop.SpliceOld
public import RoundDrop.SpliceSum

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set Splice SpinFrame
open scoped Classical

variable {d : Dim} {c : Layer d} {L : NNReal}

/-- The countable coefficient space of both components is separable.
The finite combinations of its coordinate axes are dense. -/
lemma coeff_separable : TopologicalSpace.SeparableSpace Coeff := by
  let V := Submodule.span ℂ (range axisC)
  have hd : Dense (V : Set Coeff) := by
    intro f
    apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) f)
    refine Eventually.of_forall fun S => V.sum_mem fun i _ => ?_
    have he : (lp.single 2 i (f i) : Coeff) = f i • axisC i := by
      rw [axisC,← lp.single_smul]
      simp
    rw [he]
    exact V.smul_mem _ (Submodule.subset_span (mem_range_self i))
  exact hd.isSeparable_iff.mp ((Set.countable_range axisC).isSeparable.span (R := ℂ))

lemma coeff_pair_separable : TopologicalSpace.SeparableSpace (Splice.Pair Coeff Coeff) := by
  have := coeff_separable
  have : SecondCountableTopology Coeff := UniformSpace.secondCountable_of_separable _
  infer_instance

lemma core_line (hc : c.Valid) :
    ∀ᵐ x ∂volume, x ∈ c.core.occupied → ∀ v, lineAt c x v = c.core.P x v := by
  filter_upwards [hc.overlap] with x hx ho v
  have hm : x ∈ c.occupied := Or.inl ho
  have he : c.spin x = c.core.spin x := by
    unfold Layer.spin
    split
    · exact (hx ho (by assumption)).symm
    · rfl
  rw [lineAt,ite_eq_left hm,he,Orbitals.P,ite_eq_left ho]
  rfl

lemma sea_line (hc : c.Valid) (x : Space d) (hx : c.ψ x ≠ 0) :
    lineAt c x (baseSpinor c.p) = baseSpinor c.p := by
  have hm : x ∈ c.occupied := Or.inr hx
  rw [lineAt,ite_eq_left hm, Layer.spin,ite_eq_left hx]
  exact baseSpinor_fix hc.unit

/-- Join the occupied core to the compact sea in independent coefficient
spaces. The spatial spin field on their overlap is the common line. -/
def layerFrame (hc : c.Valid) (hl : LipschitzWith L c.ψ) (hcs : HasCompactSupport c.ψ) :=
  (source hc.state c.spin).combine
    ((Packets.sea hl hcs (baseSpinor_norm hc.unit)).frame c.spin) c.spin

theorem layerFrame_data (hc : c.Valid) (hl : LipschitzWith L c.ψ) (hcs : HasCompactSupport c.ψ) :
    FrameData c hc (layerFrame hc hl hcs) := by
  let G := Packets.sea hl hcs (baseSpinor_norm hc.unit)
  have hF := source_sobolev hc.state c.spin
  have hG := G.sobolev c.spin
  refine ⟨hF.combine hG c.spin,rfl,?_,?_⟩
  · intro f hf
    refine (response_join hF.val hG.val hf).trans ?_
    rw [source_form hc.state c.spin hf,layer_packet_formula hc hcs hf]
    unfold G
    rw [Packets.sea_response hl hcs (baseSpinor_norm hc.unit) c.spin hf]
    simp_rw [Packets.mode_packet]
  · have hk := source_kinetic hc.state c.spin (lineAt c) (core_line hc)
    have ht := Packets.sea_cost hl hcs (baseSpinor_norm hc.unit) c.spin
      (fun x => (hc.range x).1) (lineAt c) (Eventually.of_forall (sea_line hc))
    filter_upwards [hk,ht] with x hx hy
    rw [layerFrame,Splice.Frame.combine_cost,hx,hy,Layer.kineticAt,add_assoc]

theorem presentations (d : Dim) : Presentations d := by
  intro c hc hcs
  have := coeff_pair_separable
  obtain ⟨_,hl⟩ := hc.lip
  exact Presented.frame _ (layerFrame_data hc hl hcs)

theorem compact_layers (d : Dim) : CompactResolution d :=
  resolution_of_presentations (presentations d)

theorem glue_cells (d : Dim) : FiniteGluing d :=
  finite_gluing (compact_layers d)

end Faces

/-- The polytope recovery states of Proposition 6.1, before rounding. -/
theorem face_trials (d : Dim) : FaceTrials d :=
  Faces.trials_of_presentations (Faces.presentations d)

end RoundDrop
