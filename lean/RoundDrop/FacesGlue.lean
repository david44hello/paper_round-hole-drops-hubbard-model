-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesCore
public import RoundDrop.Faces

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set

variable {d : Dim} {ι : Type} [Fintype ι] {q : ι → Tile d} {ψ : Space d → ℝ}
  {s : ℝ} {c : Layer d} {u : Orbitals d}

/-- Spectral realization for a single compact layer. No faces, boxes,
scales or cell estimates enter this open analytic input. -/
def CompactResolution (d : Dim) : Prop :=
  ∀ g : Layer d, g.Valid → HasCompactSupport g.ψ →
    ∃ v : Orbitals d, v.IsState ∧ v.rho =ᵐ[volume] g.rho ∧ v.kineticAt =ᵐ[volume] g.kineticAt

/-- Orthogonal direct sums of rigid copies of a compact core alone. -/
def DirectSums (d : Dim) : Prop :=
  ∀ (a : Orbitals d) (s : ℝ), a.IsState →
    (∀ᵐ x ∂volume, x ∉ OptimalBalls.cube d.toNat s → x ∉ a.occupied) →
    ∀ (ι : Type) [Fintype ι] (q : ι → Tile d),
      (Pairwise fun i j => Disjoint ((q i).box s) ((q j).box s)) → ∃ u, CoreSum a s q u

lemma CoreSum.copies (hu : CoreSum c.core s q u) (hf : Fits s q ψ) (hc : c.IsCell s)
    {v : Orbitals d} (hv : v.IsState) (hρ : v.rho =ᵐ[volume] (assembled c q ψ u).rho)
    (he : v.kineticAt =ᵐ[volume] (assembled c q ψ u).kineticAt) :
    Copies c s q ψ v := by
  refine ⟨hv.trial,fun i => ?_,?_⟩
  · filter_upwards [ae_restrict_of_ae hρ, ae_restrict_of_ae he, ae_restrict_of_ae (hu.inside i),
      ae_restrict_mem ((q i).measurable_box s)] with x hm hk hi hx
    have hp := hf.patch_inside hc hx
    have hd := congrArg (fun T : Space d →L[ℝ] ℝ => ‖T‖) (hp.fderiv_eq (𝕜 := ℝ))
    have hnorm := hd.trans ((q i).derivative c.ψ x)
    rw [hm,hk]
    simp only [Layer.rho, Layer.kineticAt, assembled, (hi hx).1, (hi hx).2.1,
      hp.eq_of_nhds, Function.comp_apply, hnorm, and_self]
  · filter_upwards [ae_restrict_of_ae hρ, ae_restrict_of_ae he,
      ae_restrict_of_ae hu.outside, ae_restrict_mem (measurable_covered s q).compl]
      with x hm hk ho hx
    have hp := patch_outside (ψ := ψ) hc (show x ∉ covered s q from hx)
    rw [hm,hk]
    simp only [Layer.rho, Layer.kineticAt, assembled, (ho hx).1, (ho hx).2, zero_add,
      hp.eq_of_nhds, hp.fderiv_eq, and_self]

theorem glue (hsum : DirectSums d) (hr : CompactResolution d) : FiniteGluing d := by
  intro c s _ hc ι _ q ψ hl hψ hrange hf
  have hoff : ∀ᵐ x ∂volume, x ∉ OptimalBalls.cube d.toNat s → x ∉ c.core.occupied := by
    obtain ⟨_,_,_,hsub,ho,_⟩ := hc
    filter_upwards [ho] with x hx h
    exact hx (fun hk => h (hsub hk))
  obtain ⟨u,hu⟩ := hsum c.core s hc.1.state hoff ι q hf.disjoint
  obtain ⟨v,hv,hm,he⟩ := hr _ (hu.valid hf hc hl hrange) (patch_compact hc hψ q)
  exact ⟨v,hu.copies hf hc hv hm he⟩

end Faces
end RoundDrop
