-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.LocalLimit
public import RoundDrop.Blowup

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Compact
variable {d : Dim} {c C : ℝ} {u : Orbitals d}

lemma energy_identity (h : u.IsState) {j : ℕ} (hj : 1 ≤ j) (y : Space d)
    {f : Space d → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    let g := fun x => f ((stretch d j)⁻¹ • (x-y))
    u.localEnergy g / surfaceScale d j =
      (∫ x, f x ∂pushed u.D₁ y j) - (1-alpha d) * (∫ x, f x ∂pushed u.D₂ y j) +
        formError u g / surfaceScale d j := by
  intro g
  obtain ⟨B,hB⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  have hg : Continuous g := hc.comp (by fun_prop)
  have hi {a : Space d → ℝ} (ha : Integrable a volume) : Integrable (fun x => g x * a x) volume :=
    ha.bdd_mul (c := B) hg.aestronglyMeasurable (Eventually.of_forall fun x => hB ⟨_,rfl⟩)
  have h₂ : 0 ≤ᵐ[volume] u.D₂ := Eventually.of_forall fun _ =>
    tsum_nonneg fun i => mul_nonneg (h.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [test hj y h.band_integral.1 h.defect_positive hc,test hj y h.normal_integral.1 h₂ hc]
  have he (x) : g x * (u.D₁ x - (1-alpha d) * u.D₂ x) =
      g x * u.D₁ x - (1-alpha d) * (g x * u.D₂ x) := by ring
  unfold formError
  simp_rw [he]
  rw [integral_sub (hi h.band_integral.1) ((hi h.normal_integral.1).const_mul _),integral_const_mul]
  unfold g
  ring

variable {N : ℕ → ℕ} {F : ∀ n, Tuple d (N n)} {b : ℕ → Space d} {p : LimitData d}

theorem convergence (hb : Size.Bounds d c C) (hL : FixedTest d)
    (ht : Tendsto N atTop atTop) (hj : ∀ i, 1 ≤ N i)
    (hf : ∀ i, Minimizes (whole d) (F i)) (h : Marginals N F b p) :
    p.Convergence N F b (fun i => pureState (F i)) := by
  obtain ⟨hv,h₁,h₂,h₃⟩ := h
  refine ⟨hv,h₁,h₂,h₃,fun f hc hs => ?_⟩
  have he := error_vanishes hb hL ht hj hf b hc hs
  have ha := ((h₁.2 f hc.continuous hs).sub
    ((h₂.2 f hc.continuous hs).const_mul (1-alpha d))).add he
  rw [add_zero] at ha
  exact ha.congr fun i =>
    (energy_identity (state_of_min hb (hj i) (hf i)).1 (hj i) (b i) hc.continuous hs).symm

theorem extraction (hb : Size.Bounds d c C) (hx : ExcessBound d)
    (hL : FixedTest d) (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β) :
    Blowup.Extraction d := by
  intro N F b R ht hj hf _ hR
  obtain ⟨k,p,hk,hE,hP,hm⟩ := simultaneous hb hx ht hj hf (b := b) (R := R) hR hβ
  exact ⟨k,p,hk,hE,hP,convergence hb hL (ht.comp hk.tendsto_atTop)
    (fun i => hj (k i)) (fun i => hf (k i)) hm⟩

end Compact

end RoundDrop
