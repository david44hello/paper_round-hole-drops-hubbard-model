-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceSum
public import RoundDrop.FacesCore
public import RoundDrop.Join

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped Classical
variable {Q : Window d} {e : Exterior} {w : ℝ} {u : Orbitals d}

def reserve (ψ : Space d → ℝ) (v : Space d → Spinor) (x : Space d) :=
  (1-ψ x^2) * ‖v x‖^2

lemma reserve_int {ψ : Space d → ℝ} (hl : Continuous ψ)
    (hr : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1) {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    Integrable (reserve ψ v) volume := by
  refine (hv.integrable_norm_pow (p := 2) (by decide)).bdd_mul (c := 1)
    ((continuous_const.sub (hl.pow 2)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (hr x).1 (hr x).2))]
  exact sub_le_self _ (sq_nonneg _)

lemma core_project (hu : u.IsState) (v : Space d → Spinor) :
    u.gammaForm v = u.gammaForm (fun x => u.P x (v x)) := by
  apply tsum_congr
  intro i
  rcases (hu.weights i).1.eq_or_lt with h|h
  · simp [← h]
  congr 2
  suffices (∫ x, ⟪u.G i x,v x⟫_ℂ) = ∫ x, ⟪u.G i x,u.P x (v x)⟫_ℂ by rw [this]
  apply integral_congr_ae
  filter_upwards [hu.aligned i h] with x hx
  have he (z : Spinor) : ⟪u.G i x,u.P x z⟫_ℂ = ⟪u.P x (u.G i x),z⟫_ℂ := by
    unfold Orbitals.P
    split
    · exact SpinFrame.pauliProject_self_adjoint _ _ _
    simp
  rw [he,hx]

lemma dominance {c : Layer d} (h : c.core.IsState) (hp : ‖c.p‖ = 1)
    (hl : Continuous c.ψ) (hr : ∀ x, c.ψ x ∈ Set.Icc (0:ℝ) 1)
    (ho : ∀ᵐ x ∂volume, x ∈ c.core.occupied → c.ψ x ≠ 0 → c.core.spin x = c.p)
    (hb : ∀ v : Space d → Spinor, MemLp v 2 volume →
      c.core.gammaForm v ≤ ∫ x, reserve c.ψ v x) : c.dominance := by
  intro v hv
  rw [core_project h]
  have hm := h.projected hv
  refine (hb _ hm).trans (integral_mono_ae (reserve_int hl hr hm)
    (Faces.allowance_int (c := c) h hp hl hr hv) ?_)
  filter_upwards [ho] with x hx
  unfold reserve
  refine mul_le_mul_of_nonneg_left ?_
    (sub_nonneg.mpr (pow_le_one₀ (hr x).1 (hr x).2))
  rw [Faces.layer_projection]
  split
  · next hn =>
    by_cases hc : x ∈ c.core.occupied
    · simp [Orbitals.P,hc,hx hc hn]
    simp [Orbitals.P,hc]
  exact le_rfl

namespace Frame

variable (F : Frame d E)

/-- Conditions on the unsplit quadratic form sufficient for making the
inner spectral state. No eigenvectors or occupancy numbers are inputs. -/
structure Boundary (Q : Window d) (e : Exterior) (w : ℝ) (u : Orbitals d)
    (p : Direction) (ψ : Space d → ℝ) : Prop where
  ready : F.Prepared
  unit : ‖p‖ = 1
  lip : ∃ L, LipschitzWith L ψ
  range : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1
  overlap : ∀ᵐ x ∂volume, x ∈ F.occupied → ψ x ≠ 0 → F.n x = p
  bound : ∀ v : Space d → Spinor, MemLp v 2 volume →
    ‖response F.A v‖^2 ≤ ∫ x, reserve ψ v x
  outer : ∀ᵐ x ∂volume, Q.depth x ≤ -w → x ∉ F.occupied
  inner : ∀ x, -w/2 ≤ Q.depth x → ψ x = 0
  tail : ∀ x, Q.depth x ≤ -w → ψ x = Q.tail e x
  inside : ∀ v : Wave d, (∀ᵐ x ∂volume, Q.depth x ≤ 3*w → v x = 0) →
    ‖response F.A v‖^2 = u.gammaForm v

def price (ψ : Space d → ℝ) (x : Space d) :=
  F.kinetic x - kappaConst d * F.rho x + rhoStarConst d * ‖fderiv ℝ ψ x‖^2 +
    aCost d * ((F.occupied ∪ {x | ψ x ≠ 0}).indicator (fun _ => (1:ℝ)) x - ψ x^2)

variable {F} {p : Direction} {ψ : Space d → ℝ}

theorem realize_layer [TopologicalSpace.SeparableSpace E]
    (h : F.Boundary Q e w u p ψ) :
    ∃ c : Layer d, Q.followsWall e w c ∧ Q.retains w u c ∧
      c.energyIn (Q.inside w) = ∫ x in Q.inside w, F.price ψ x := by
  obtain ⟨L,hL⟩ := h.lip
  have hc : F.contractive := by
    intro v hv
    refine (h.bound _ hv).trans (integral_mono (reserve_int hL.continuous h.range hv)
      (hv.integrable_norm_pow (p := 2) (by decide)) ?_)
    exact fun x => mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
  obtain ⟨v,hv,hstate⟩ := diagonalize h.ready.toSobolev
  have hs := hstate h.ready hc
  let c : Layer d := ⟨v,p,ψ⟩
  have ho : ∀ᵐ x ∂volume, x ∈ v.occupied → ψ x ≠ 0 → v.spin x = p := by
    filter_upwards [hv.region,h.overlap] with x hx h₁ hx' hn
    rw [hv.spin,h₁ (hx.mp hx') hn]
  have hd : c.dominance := dominance (c := c) hs h.unit hL.continuous h.range ho
    (fun f hf => (hv.form f hf).trans_le (h.bound f hf))
  refine ⟨c,⟨⟨hs,h.unit,h.lip,h.range,ho,hd⟩,?_,h.inner,h.tail⟩,?_,?_⟩
  · filter_upwards [hv.region,h.outer] with x hx hx' hq
    exact fun hm => hx' hq (hx.mp hm)
  · intro f hf
    exact (hv.form f (Lp.memLp f)).trans (h.inside f hf)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hv.region,ae_restrict_of_ae hv.density,
    ae_restrict_of_ae hv.energy] with x hx hr hk
  have he : x ∈ c.occupied ↔ x ∈ F.occupied ∪ {z | ψ z ≠ 0} := or_congr hx Iff.rfl
  simp only [Layer.kineticAt,Layer.rho,Set.indicator_apply,he,price,c,hk,hr]
  ring

end Frame
end RoundDrop.Splice
