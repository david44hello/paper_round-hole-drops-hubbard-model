-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Push
public import RoundDrop.Vague

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Compact
variable {d : Dim} {μ : ℕ → Measure (Space d)} {ν : Measure (Space d)}

lemma further (h : vague μ ν) {k : ℕ → ℕ} (hk : StrictMono k) :
    vague (μ ∘ k) ν :=
  ⟨h.1,fun f hc hs => (h.2 f hc hs).comp hk.tendsto_atTop⟩

variable {N : ℕ → ℕ} {G : ∀ n, Tuple d (N n)} {b : ℕ → Space d} {c C R : ℝ}

def Marginals (N : ℕ → ℕ) (G : ∀ n, Tuple d (N n)) (b : ℕ → Space d)
    (p : LimitData d) : Prop :=
  Tendsto (fun i => volume (symmDiff (scaledPhase (G i) (b i)) p.E)) atTop (𝓝 0) ∧
    vague (fun i => pushed (pureState (G i)).D₁ (b i) (N i)) p.μ₁ ∧
    vague (fun i => pushed (pureState (G i)).D₂ (b i) (N i)) p.μ₂ ∧
    vague (fun i => pushed (pureState (G i)).D₃ (b i) (N i)) p.μ₃

/-- After first extracting the phase, select a common subsequence for
the three measures. The perimeter measure comes from the BV theorem. -/
theorem simultaneous (hb : Size.Bounds d c C) (hx : ExcessBound d)
    (ht : Tendsto N atTop atTop) (hj : ∀ i, 1 ≤ N i)
    (hf : ∀ i, Minimizes (whole d) (G i))
    (hR : ∀ i, ∀ᵐ x ∂volume, x ∈ phase (G i) → ‖(stretch d (N i))⁻¹ • (x-b i)‖ ≤ R)
    (hβ : ∀ E, Profile d E → ∃ β, PerimeterMeasure E β) :
    ∃ (k : ℕ → ℕ) (p : LimitData d), StrictMono k ∧ Profile d p.E ∧ PerimeterMeasure p.E p.β ∧
      Marginals (N ∘ k) (fun i => G (k i)) (b ∘ k) p := by
  obtain ⟨k,E,hk,hE,h⟩ := phase_compactness hb hx ht hj hf hR
  obtain ⟨β,hper⟩ := hβ E hE
  obtain ⟨M,_,hM⟩ := minimizer_control hb hx
  have ha (i) := component_mass (state_of_min hb (hj i) (hf i)).1 (hj i) (b i)
    (hM _ (hj i) _ (hf i))
  obtain ⟨l,μ₁,hl,h₁⟩ := vague_subseq _ (fun i => (ha (k i)).1.1) (fun i => (ha (k i)).1.2)
  obtain ⟨m,μ₂,hm,h₂⟩ := vague_subseq _ (fun i => (ha (k (l i))).2.1.1)
    (fun i => (ha (k (l i))).2.1.2)
  obtain ⟨n,μ₃,hn,h₃⟩ := vague_subseq _ (fun i => (ha (k (l (m i)))).2.2.1)
    (fun i => (ha (k (l (m i)))).2.2.2)
  exact ⟨k ∘ l ∘ m ∘ n,⟨E,β,μ₁,μ₂,μ₃⟩,hk.comp (hl.comp (hm.comp hn)),hE,hper,
    h.comp (hl.comp (hm.comp hn)).tendsto_atTop, further h₁ (hm.comp hn),further h₂ hn,h₃⟩

end Compact

end RoundDrop
