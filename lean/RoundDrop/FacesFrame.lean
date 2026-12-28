-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesDensity
public import RoundDrop.SpliceRealize

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Splice
open scoped Classical

variable {d : Dim} {c : Layer d} {hc : c.Valid}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The prescribed line, independent of the coefficient-space realization. -/
def lineAt (c : Layer d) (x : Space d) : Splice.Line :=
  if x ∈ c.occupied then Splice.line (c.spin x) else 0

/-- Local inputs for a frame containing the old orbitals and the sea.
Only its derivative rows need a local trace calculation. -/
structure FrameData (c : Layer d) (hc : c.Valid) (F : Splice.Frame d E) : Prop where
  sobolev : F.Sobolev
  spin : F.n = c.spin
  form : ∀ f : Space d → Spinor, ∀ h : MemLp f 2 volume,
    ‖response F.A f‖^2 = c.gammaForm (h.toLp f) (hc.cut _)
  grad : ∀ᵐ x ∂volume, (∑ a, costSq d (lineAt c x) (F.D a x)) = c.kineticAt x

/-- Open concrete frame construction at a single compact layer. -/
inductive Presented (c : Layer d) (hc : c.Valid) : Prop where
  | frame {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E] (F : Splice.Frame d E) (h : FrameData c hc F)

def Presentations (d : Dim) : Prop :=
  ∀ c : Layer d, ∀ hc : c.Valid, HasCompactSupport c.ψ → Presented c hc

lemma FrameData.diagonal {F : Splice.Frame d E} (h : FrameData c hc F)
    {u : Orbitals d} (hu : F.Expansion u) : Diagonal c hc u := by
  refine ⟨hu.nonneg,hu.h1,hu.gram,hu.finite,fun f hf => ?_⟩
  rw [← h.form f hf]
  exact hu.resolution f hf

theorem FrameData.realize [TopologicalSpace.SeparableSpace E] {F : Splice.Frame d E}
    (h : FrameData c hc F) (hcs : HasCompactSupport c.ψ) :
    ∃ u : Orbitals d, u.IsState ∧ u.rho =ᵐ[volume] c.rho ∧ u.kineticAt =ᵐ[volume] c.kineticAt := by
  obtain ⟨u,hu,_⟩ := Splice.Frame.diagonalize h.sobolev
  have hd := h.diagonal hu
  have hr := density_trace d c hc hcs u hd
  have hs := (hd.state_with_spin hcs hr).1
  have he : {u with spin := c.spin} = u := by rw [← h.spin,← hu.spin]
  rw [he] at hs
  refine ⟨u,hs,hr,hu.energy.trans ?_⟩
  filter_upwards [hu.density.symm.trans hr,h.grad] with x hx hg
  have ho : x ∈ F.occupied ↔ x ∈ c.occupied := by
    change 0 < F.rho x ↔ _
    rw [hx,positive_layer hc]
  have hp : F.P x = lineAt c x := by
    simp only [Splice.Frame.P,lineAt,h.spin,ho]
  rw [Splice.Frame.kinetic,hp]
  exact hg

theorem resolution_of_presentations (h : Presentations d) : CompactResolution d := by
  intro c hc hcs
  obtain ⟨F,hF⟩ := h c hc hcs
  exact hF.realize hcs

theorem trials_of_presentations (h : Presentations d) : FaceTrials d :=
  faceTrials_of_resolution (surface_order d) (resolution_of_presentations h)

end Faces
end RoundDrop
