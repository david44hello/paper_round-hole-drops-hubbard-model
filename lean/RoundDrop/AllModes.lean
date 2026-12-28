-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FiniteModes
public import RoundDrop.WeightedModes

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open RoundDrop.Compact
open Orbitals
namespace LocalizationProof
variable {d : Dim} {u : Orbitals d} {f : Space d → ℝ}

def sumBand (u : Orbitals d) (g : Space d → ℝ) (x : Space d) :=
  ∑' i, u.ν i * u.frequencyDensity g i x

def bandError (u : Orbitals d) (f : Space d → ℝ) (x : Space d) :=
  f x * sumBand u high x - f x * sumBand u low x + kappaConst d * (f x * u.rho x) -
    (f x * u.kineticAt x + (1-alpha d) * (f x * u.D₂ x) +
      ∑ a, dAxis a f x * u.halfSlope a x)

lemma jet_rewrite (h : u.IsState) (f : Space d → ℝ) :
    ∀ᵐ x ∂volume, ∀ i,
      f x * (u.ν i * u.orbital i x) + (1-alpha d) * (f x * (u.ν i * u.normal i x)) +
      (∑ a, dAxis a f x * cross u a i x) = u.ν i * jet (u.G i) (u.grad i) f x := by
  filter_upwards [h.pythagoras] with x hx i
  unfold orbital normal cross jet
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hx (u.grad i a x)]
  ring

lemma mode_series (hf : SmoothTest f) (h : u.IsState) :
    Series (fun i x => u.ν i * modeCost u i f x) (bandError u f) := by
  have h1 := band_series h hf (fun i => (h.high_bound i).1) h.energy_high
  have h2 := band_series h hf (fun i => (h.low_bound i).1) h.energy_low
  have hk := (kinetic_series h hf).add ((normal_series h hf).mul (1-alpha d))
  have hh := ((h1.sub h2).add ((rho_series h hf).mul (kappaConst d))).sub
    (hk.add (Series.sum (cross_series h hf)))
  let F (i : ℕ) (x : Space d) := f x * (u.ν i * u.frequencyDensity high i x) -
    f x * (u.ν i * u.frequencyDensity low i x) + kappaConst d * (f x * (u.ν i * ‖u.G i x‖^2)) -
    (f x * (u.ν i * u.orbital i x) + (1-alpha d) * (f x * (u.ν i * u.normal i x)) +
      ∑ a, dAxis a f x * cross u a i x)
  have he (i : ℕ) : F i =ᵐ[volume] (fun x => u.ν i * modeCost u i f x) := by
    filter_upwards [jet_rewrite h f] with x hx
    unfold F modeCost
    rw [hx i]
    ring
  refine ⟨fun i => (hh.source i).congr (he i),hh.target,?_⟩
  have hs : (fun i => ∫ x, u.ν i * modeCost u i f x) = fun i => ∫ x, F i x :=
    funext fun i => (integral_congr_ae (he i)).symm
  rw [hs]
  exact hh.limit

lemma all_modes (d : Dim) : ∃ D : ℝ, 0 < D ∧ ∀ f : Space d → ℝ, SmoothTest f →
    ∀ u : Orbitals d, u.IsState → |∫ x, bandError u f x| ≤ D * budget u * cost f := by
  obtain ⟨D,hD,h⟩ := finite_bound d
  exact ⟨D,hD,fun f hf u hu => (mode_series hf hu).limit_bound (h f hf u hu)⟩

def seaDensity (u : Orbitals d) (x : Space d) :=
  ∫ y in u.occupied, ‖lowKernel (x-y)‖ ^ 2

def seaError (u : Orbitals d) (f : Space d → ℝ) :=
  (∫ x, f x * seaDensity u x) - aCost d * ∫ x in u.occupied, f x

lemma SmoothTest.product (hf : SmoothTest f) {g : Space d → ℝ} (hg : Integrable g volume) :
    Integrable (fun x => f x * g x) volume := by
  obtain ⟨hc,hs⟩ := hf.facts
  obtain ⟨C,hC⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
  exact hg.bdd_mul (c := C) hc.aestronglyMeasurable (Eventually.of_forall fun x => hC ⟨x,rfl⟩)

lemma form_decomposition (hf : SmoothTest f) (h : u.IsState) :
    -formError u f = (∫ x, bandError u f x) + seaError u f := by
  have hb := (mode_series hf h).target
  have hs : Integrable (seaDensity u) volume := (Kernel.seaTerm_spec h.measure (kappaConst d)).1
  have hfs := hf.product hs
  have hh : Integrable (u.occupied.indicator f) volume :=
    (hf.facts.1.integrable_of_hasCompactSupport hf.facts.2).indicator₀ h.occ
  have ht := h.trial.price_integral.1
  have hc := (Series.sum (cross_series h hf)).target
  have hn := h.normal_integral.1
  have hi : Integrable (fun x => f x * (u.D₁ x - (1-alpha d) * u.D₂ x)) volume :=
    hf.product (h.band_integral.1.sub (hn.const_mul (1-alpha d)))
  have hloc : Integrable (fun x => f x * u.localExcess x +
      ∑ a, dAxis a f x * u.halfSlope a x) volume := (hf.product ht).add hc
  unfold formError seaError localEnergy
  have hdiff : Integrable (fun x => f x * seaDensity u x - aCost d * u.occupied.indicator f x)
      volume := hfs.sub (hh.const_mul _)
  rw [neg_sub,← integral_sub hi hloc,← integral_indicator₀ h.occ,← integral_const_mul,
    ← integral_sub hfs (hh.const_mul _),← integral_add hb hdiff]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply,bandError,D₁,localExcess,sumBand,seaDensity]
  by_cases hx : x ∈ u.occupied <;> simp only [Set.indicator_of_mem,Set.indicator_of_notMem,hx,
    not_false_eq_true] <;> ring

end LocalizationProof

end RoundDrop
