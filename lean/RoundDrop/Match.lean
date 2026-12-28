-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FourierPair

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
namespace LocalizationProof

variable {d : Dim} {f : Space d → ℝ}

structure Match (f : Space d → ℝ) (s : Space d → ℂ) (k : Space d → Space d → ℂ) : Prop where
  src : Integrable s volume
  inside : ∀ q, Integrable (k q) volume
  out : Integrable (fun q => four f q * ∫ ξ, k q ξ) volume
  eq : (∫ x, s x) = ∫ q, four f q * ∫ ξ, k q ξ

namespace Match
variable {s t : Space d → ℂ} {k l : Space d → Space d → ℂ}

lemma congr (a : Match f s k) (hs : ∀ x, s x = t x) (hk : ∀ q ξ, k q ξ = l q ξ) :
    Match f t l := (funext hs) ▸ ((funext fun q => funext (hk q)) ▸ a)

lemma add (a : Match f s k) (b : Match f t l) :
    Match f (fun x => s x + t x) (fun q ξ => k q ξ + l q ξ) := by
  have he (q) : four f q * (∫ ξ, k q ξ + l q ξ) =
      four f q * (∫ ξ, k q ξ) + four f q * (∫ ξ, l q ξ) := by
    rw [integral_add (a.inside q) (b.inside q),mul_add]
  refine ⟨a.src.add b.src,fun q => (a.inside q).add (b.inside q),?_,?_⟩
  · simp_rw [he]; exact a.out.add b.out
  simp_rw [he]
  rw [integral_add a.src b.src,integral_add a.out b.out,a.eq,b.eq]

lemma mul (a : Match f s k) (z : ℂ) :
    Match f (fun x => z * s x) (fun q ξ => z * k q ξ) := by
  have he (q) : four f q * (∫ ξ, z * k q ξ) = z * (four f q * ∫ ξ, k q ξ) := by
    rw [integral_const_mul,mul_left_comm]
  refine ⟨a.src.const_mul z,fun q => (a.inside q).const_mul z,?_,?_⟩
  · simp_rw [he]; exact a.out.const_mul z
  simp_rw [he]
  rw [integral_const_mul,integral_const_mul,a.eq]

lemma sub (a : Match f s k) (b : Match f t l) :
    Match f (fun x => s x - t x) (fun q ξ => k q ξ - l q ξ) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add (b.mul (-1))

lemma sum {ι : Type} {s : ι → Space d → ℂ} {k : ι → Space d → Space d → ℂ}
    {S : Finset ι} (h : ∀ i ∈ S, Match f (s i) (k i)) :
    Match f (fun x => ∑ i ∈ S, s i x) (fun q ξ => ∑ i ∈ S, k i q ξ) := by
  have he (q) : four f q * (∫ ξ, ∑ i ∈ S, k i q ξ) = ∑ i ∈ S, four f q * (∫ ξ, k i q ξ) := by
    rw [integral_finsetSum _ (fun i hi => (h i hi).inside q),Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i hi => (h i hi).src),
    fun q => integrable_finsetSum _ (fun i hi => (h i hi).inside q),?_,?_⟩
  · simp_rw [he]; exact integrable_finsetSum _ (fun i hi => (h i hi).out)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i hi => (h i hi).src),
    integral_finsetSum _ (fun i hi => (h i hi).out)]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

end Match

def Transforms (v V : Space d → Spinor) :=
  ∃ hv : MemLp v 2 volume, ((𝓕 (hv.toLp _) : Wave d) : Space d → Spinor) =ᵐ[volume] V

variable {v w V W : Space d → Spinor}

lemma pairing_match (hf : SmoothTest f) (hv : Transforms v V) (hw : Transforms w W) :
    Match f (fun x => (f x : ℂ) * ⟪v x,w x⟫_ℂ) (fun q ξ => ⟪V (ξ+q),W ξ⟫_ℂ) := by
  obtain ⟨hv,ha⟩ := hv
  obtain ⟨hw,hb⟩ := hw
  have hm := pair_momentum hv hw ha hb
  have hi := Closure.intInner hv hw
  obtain ⟨ho,he⟩ := tested_fourier hf hi
  have hh (q) : 𝓕⁻ (fun x => ⟪v x,w x⟫_ℂ) q = ∫ ξ, ⟪V (ξ+q),W ξ⟫_ℂ := (hm q).2
  simp_rw [hh] at ho he
  obtain ⟨C,hC⟩ := hf.1.continuous.norm.bddAbove_range_of_hasCompactSupport hf.2.1.norm
  exact ⟨hi.bdd_mul (c := C) hf.1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => hC ⟨x,rfl⟩),fun q => (hm q).1,ho,he⟩

lemma derivative_match (hf : SmoothTest f) (hv : Transforms v V) (hw : Transforms w W)
    (a : Fin d.toNat) :
    Match f (fun x => (dAxis a f x : ℂ) * ⟪v x,w x⟫_ℂ)
      (fun q ξ => coeff q a * ⟪V (ξ+q),W ξ⟫_ℂ) := by
  have h := pairing_match (hf.partial a) hv hw
  refine ⟨h.src,fun q => (h.inside q).const_mul _,?_,?_⟩
  · simp_rw [integral_const_mul,← mul_assoc, mul_comm (four f _) (coeff _ _),← four_partial hf]
    exact h.out
  rw [h.eq]
  apply integral_congr_ae
  filter_upwards with q
  rw [integral_const_mul,four_partial hf]
  ring

end LocalizationProof

end RoundDrop
