-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.StateTrace

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace LocalizationProof

variable {d : Dim}
structure Series (F : ℕ → Space d → ℝ) (f : Space d → ℝ) : Prop where
  source : ∀ i, Integrable (F i) volume
  target : Integrable f volume
  limit : HasSum (fun i => ∫ x, F i x) (∫ x, f x)

namespace Series
variable {F G : ℕ → Space d → ℝ} {f g : Space d → ℝ}

lemma of_norm (hi : ∀ i, Integrable (F i) volume)
    (hs : Summable fun i => ∫ x, ‖F i x‖) :
    Series F (fun x => ∑' i, F i x) := by
  have he (i) : eLpNorm (F i) 1 volume = ENNReal.ofReal (∫ x, ‖F i x‖) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hi i).1,ofReal_integral_norm_eq_lintegral_enorm (hi i)]
  have ha := summable_norm_of_tsum_eLpNorm_ne_top (f := F) (μ := volume) (p := 1) le_rfl
    (by simp_rw [he]; exact hs.tsum_ofReal_ne_top)
  have hm : AEMeasurable (fun x => ∑' i, F i x) volume :=
    AEMeasurable.tsum fun i => (hi i).aemeasurable
  have hb := Orbitals.positive_series (fun i x => norm_nonneg (F i x)) (fun i => (hi i).norm) hs
  exact ⟨hi,hb.1.mono' hm.aestronglyMeasurable (ha.mono fun x hx => norm_tsum_le_tsum_norm hx),
    hasSum_integral_of_summable_integral_norm hi hs⟩

lemma weighted (hi : ∀ i, Integrable (F i) volume)
    (hs : Summable fun i => ∫ x, ‖F i x‖)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Series (fun i x => f x * F i x) (fun x => f x * ∑' i, F i x) := by
  obtain ⟨B,hB⟩ := hf.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hi' (i : ℕ) : Integrable (fun x => f x * F i x) volume :=
    (hi i).bdd_mul (c := B) hf.aestronglyMeasurable (Eventually.of_forall fun x => hB ⟨x,rfl⟩)
  simp_rw [← tsum_mul_left]
  apply of_norm hi'
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
    (hs.mul_left B)
  rw [← integral_const_mul]
  exact integral_mono (hi' i).norm ((hi i).norm.const_mul B) fun x =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hB ⟨x,rfl⟩) (norm_nonneg _))

lemma nonneg (hi : ∀ i, Integrable (F i) volume) (hn : ∀ i x, 0 ≤ F i x)
    (hs : Summable fun i => ∫ x, F i x) (hf : Continuous f) (hc : HasCompactSupport f) :
    Series (fun i x => f x * F i x) (fun x => f x * ∑' i, F i x) :=
  weighted hi (by simpa only [Real.norm_of_nonneg (hn _ _)] using hs) hf hc

lemma add (a : Series F f) (b : Series G g) :
    Series (fun i x => F i x + G i x) (fun x => f x + g x) := by
  refine ⟨fun i => (a.source i).add (b.source i),a.target.add b.target,?_⟩
  simp_rw [fun i => integral_add (a.source i) (b.source i),integral_add a.target b.target]
  exact a.limit.add b.limit

lemma sub (a : Series F f) (b : Series G g) :
    Series (fun i x => F i x - G i x) (fun x => f x - g x) := by
  refine ⟨fun i => (a.source i).sub (b.source i),a.target.sub b.target,?_⟩
  simp_rw [fun i => integral_sub (a.source i) (b.source i),integral_sub a.target b.target]
  exact a.limit.sub b.limit

lemma mul (a : Series F f) (t : ℝ) : Series (fun i x => t * F i x) (fun x => t * f x) := by
  refine ⟨fun i => (a.source i).const_mul _,a.target.const_mul _,?_⟩
  simp_rw [integral_const_mul]
  exact a.limit.mul_left _

lemma sum {ι : Type} [Fintype ι] {F : ι → ℕ → Space d → ℝ} {f : ι → Space d → ℝ}
    (h : ∀ a, Series (F a) (f a)) :
    Series (fun i x => ∑ a, F a i x) (fun x => ∑ a, f a x) := by
  have hi (i a) (_ : a ∈ Finset.univ) := (h a).source i
  have ht := fun a (_ : a ∈ Finset.univ) => (h a).target
  refine ⟨fun i => integrable_finsetSum _ (hi i),integrable_finsetSum _ ht,?_⟩
  simp_rw [fun i => integral_finsetSum _ (hi i),integral_finsetSum _ ht]
  exact hasSum_sum fun a _ => (h a).limit

lemma limit_bound {B : ℝ} (h : Series F f) (hs : ∀ S : Finset ℕ, |∫ x, ∑ i ∈ S, F i x| ≤ B) :
    |∫ x, f x| ≤ B := by
  have ht : Tendsto (fun S : Finset ℕ => ∑ i ∈ S, ∫ x, F i x) atTop (𝓝 (∫ x, f x)) := h.limit
  refine le_of_tendsto ht.abs (Eventually.of_forall fun S => ?_)
  rw [← integral_finsetSum S (fun i _ => h.source i)]
  exact hs S

end Series
end LocalizationProof

end RoundDrop
