-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesMotion
public import RoundDrop.FacesDiagonal
public import HubbardRegion.Size.Bounds

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set HubbardSurface.Sec1
open scoped Classical

variable {d : Dim} {c : Layer d} {u : Orbitals d} {hc : c.Valid}

/-- Open spectral input for adding a compactly cut-off sea. -/
def Expansion (d : Dim) : Prop :=
  ∀ c : Layer d, ∀ hc : c.Valid, HasCompactSupport c.ψ → ∃ u, Diagonal c hc u

def DensityTrace (d : Dim) : Prop :=
  ∀ c : Layer d, ∀ hc : c.Valid, HasCompactSupport c.ψ →
    ∀ u, Diagonal c hc u → u.rho =ᵐ[volume] c.rho

/-- Open kinetic trace identity for the same quadratic form. The spectral
vectors use the prescribed spin line, whose alignment is proved separately. -/
def KineticTrace (d : Dim) : Prop :=
  ∀ c : Layer d, ∀ hc : c.Valid, HasCompactSupport c.ψ →
    ∀ u, Diagonal c hc u → u.IsState → u.P =ᵐ[volume] c.P →
      u.kineticAt =ᵐ[volume] c.kineticAt

lemma positive_layer (hc : c.Valid) (x : Space d) : 0 < c.rho x ↔ x ∈ c.occupied := by
  have h0 := hc.state.density_nonneg x
  have h1 := rhoStarConst_pos d
  change 0 < c.core.rho x + rhoStarConst d * c.ψ x ^ 2 ↔ 0 < c.core.rho x ∨ c.ψ x ≠ 0
  by_cases hz : c.ψ x = 0
  · simp [hz]
  exact iff_of_true (add_pos_of_nonneg_of_pos h0 (mul_pos h1 (sq_pos_of_ne_zero hz))) (Or.inr hz)

lemma Diagonal.state_with_spin (h : Diagonal c hc u) (hcs : HasCompactSupport c.ψ)
    (hr : u.rho =ᵐ[volume] c.rho) :
    let v := {u with spin := c.spin}
    v.IsState ∧ v.P =ᵐ[volume] c.P := by
  let v := {u with spin := c.spin}
  have ho : ∀ᵐ x ∂volume, x ∈ v.occupied ↔ x ∈ c.occupied := by
    filter_upwards [hr] with x hx
    change 0 < u.rho x ↔ _
    rw [hx,positive_layer hc]
  have hp : v.P =ᵐ[volume] c.P := by
    filter_upwards [ho] with x hx
    funext z
    simp only [Orbitals.P,Layer.P,hx]
    rfl
  refine ⟨?_,hp⟩
  refine ⟨h.weights,h.h1,h.gram,h.finite,?_,?_,?_,?_,?_⟩
  · obtain ⟨B,hB⟩ := hc.state.bounded
    refine ⟨B + rhoStarConst d,?_⟩
    filter_upwards [hB,hr] with x hx he
    change u.rho x ≤ _
    rw [he,Layer.rho]
    exact add_le_add hx (mul_le_of_le_one_right (rhoStarConst_pos d).le
      (pow_le_one₀ (hc.range x).1 (hc.range x).2))
  · obtain ⟨R,hR⟩ := hc.state.compact
    obtain ⟨S,hS⟩ := (show IsCompact (tsupport c.ψ) from hcs).isBounded.subset_closedBall 0
    refine ⟨max R S,?_⟩
    filter_upwards [ho,hR] with x hx h₀ hv
    rcases hx.mp hv with h'|h'
    · exact (h₀ h').trans (le_max_left _ _)
    exact (mem_closedBall_zero_iff.mp (hS (subset_closure h'))).trans (le_max_right _ _)
  · obtain ⟨_,hl⟩ := hc.lip
    let A := {x | c.ψ x ≠ 0}
    have hm : MeasurableSet A := (isClosed_eq hl.continuous continuous_const).isOpen_compl.measurableSet
    have hmeas : AEStronglyMeasurable (A.piecewise (fun _ => c.p) c.core.magnet) volume :=
      AEStronglyMeasurable.piecewise hm.nullMeasurableSet aestronglyMeasurable_const
        hc.state.measurable.restrict
    refine hmeas.congr ?_
    filter_upwards [ho] with x hx
    rw [Orbitals.magnet,Set.indicator_apply,hx]
    change A.piecewise (fun _ => c.p) c.core.magnet x =
      if x ∈ c.occupied then c.spin x else 0
    by_cases hψ : c.ψ x = 0 <;>
      simp [A,Set.piecewise,Orbitals.magnet,Set.indicator_apply,Layer.spin,Layer.occupied,hψ]
  · filter_upwards [ho,unit_spin hc] with x hx hunit hv
    exact hunit (hx.mp hv)
  · intro i hi
    filter_upwards [hp,h.alignment hcs i hi] with x hx hline
    rw [hx]
    exact hline

lemma Diagonal.state (h : Diagonal c hc u) (hcs : HasCompactSupport c.ψ)
    (hr : u.rho =ᵐ[volume] c.rho) :
    ∃ v : Orbitals d, Diagonal c hc v ∧ v.IsState ∧ v.rho =ᵐ[volume] c.rho ∧
      v.P =ᵐ[volume] c.P := by
  obtain ⟨hs,hp⟩ := h.state_with_spin hcs hr
  exact ⟨{u with spin := c.spin},⟨h.nonneg,h.h1,h.gram,h.finite,h.resolution⟩,hs,hr,hp⟩

theorem compact_resolution (he : Expansion d) (hr : DensityTrace d) (hk : KineticTrace d) :
    CompactResolution d := by
  intro c hc hcs
  obtain ⟨u,hu⟩ := he c hc hcs
  obtain ⟨v,hv,hs,hρ,hp⟩ := hu.state hcs (hr c hc hcs u hu)
  exact ⟨v,hs,hρ,hk c hc hcs v hv hs hp⟩

lemma surface_order (d : Dim) : SurfaceOrder d := by
  obtain ⟨_,C,h⟩ := Size.energy_bounds d
  refine ⟨C,h.pos.trans h.large,fun j hj => ⟨?_,h.high j hj⟩⟩
  exact (le_add_of_nonneg_right (mul_nonneg h.pos.le (scale_pos d hj).le)).trans (h.low j hj)

theorem trials (he : Expansion d) (hr : DensityTrace d) (hk : KineticTrace d) :
    FaceTrials d :=
  faceTrials_of_resolution (surface_order d) (compact_resolution he hr hk)

end Faces
end RoundDrop
