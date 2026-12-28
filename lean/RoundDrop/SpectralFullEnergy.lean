-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpectralFullParseval
public import HubbardRegion.Variation.First

@[expose] public section
noncomputable section
namespace RoundDrop.Variational

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate
open Ortho Wave

variable {d : Dim} {j : ℕ} {F : Tuple d j}

private lemma square_of_sob (hf : SobolevTuple (whole d) F) : Closure.Square volume F :=
  ⟨fun i => (hf i).1,fun i a => ((hf i).2 a).1⟩

/-- The real part of the mixed form is a fixed test against the weak gradient. -/
private lemma form_test (hf : SobolevTuple (whole d) F) (u v : Wave F) :
    RCLike.re (form u v) =
      ∑ a, ∫ x, ⟪Closure.testVec F x (u.grad a x), v.grad a x⟫_ℝ := by
  have ht (a) := (square_of_sob hf).test (u.sob.2 a).1
  rw [Wave.form, ← integral_re (Wave.integrable hf u v),
    ← integral_finsetSum _ (fun a _ => Closure.intReal (ht a) (v.sob.2 a).1)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Wave.integrand, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Variation.pairingQ_eq, Variation.pairingQ, Closure.inner_re, Closure.inner_re]
  simp [fibreMap, RCLike.re_to_complex, Complex.mul_re]

private lemma grad_bound (hf : SobolevTuple (whole d) F) (r : Wave F) (a : Fin d.toNat) :
    (∫ x, ‖r.grad a x‖ ^ 2) ≤ orbitalCost F r.grad / (alpha d / 2) := by
  rw [le_div_iff₀ (half_pos (alpha_pos d)),mul_comm,← integral_const_mul]
  refine integral_mono (((r.sob.2 a).1.integrable_norm_pow (p := 2)
    (by decide)).const_mul _) (integrable_finsetSum _ fun b _ =>
      (square_of_sob hf).integrableQ (r.sob.2 b).1) (fun x => ?_)
  have h : alpha d / 2 * ‖r.grad a x‖ ^ 2 ≤ Closure.Q F x (r.grad a x) := by
    simpa [Closure.Q] using Closure.two_squares _ (alpha_pos d) (alpha_le_one d)
      0 (r.grad a x) (project F x (r.grad a x)) 0
  have hq (b) : 0 ≤ Closure.Q F x (r.grad b x) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (alpha_pos d).le (sq_nonneg _))
  exact h.trans (Finset.single_le_sum (fun b _ => hq b) (Finset.mem_univ a))

/-- Bounded-energy remainders converging to zero in L² have a subsequence
on which the mixed form against any fixed test tends to zero. -/
private lemma form_subsequence (hf : Minimizes (whole d) F) (hj : 1 ≤ j)
    (r : ℕ → Wave F) (ht : Tendsto (fun n => (r n).l2) atTop (𝓝 0))
    {C : ℝ} (hb : ∀ n, orbitalCost F (r n).grad ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ u : Wave F,
      Tendsto (fun n => RCLike.re (form u (r (k n)))) atTop (𝓝 0) := by
  have hc := ((HubbardRegion.lemma_2_5 d j hj).1.2 F hf).1
  have hs (n) : ∀ᵐ x ∂volume, x ∉ HubbardRegion.support (whole d) F → (r n).val x = 0 := by
    filter_upwards [Slab.supported_phase F, (r n).fixed] with x hx hp h
    rw [← hp]
    simp [fibreMap,project,zero_off_phase F (mt hx h)]
  obtain ⟨B,hB⟩ := (ht.norm.pow 2).bddAbove_range
  have hm (n) : (∫ x, ‖(r n).val x‖ ^ 2) ≤ B := by
    rw [Complex.ofReal_injective ((mass_self (r n)).symm.trans (mass_l2 (r n)))]
    exact hB (Set.mem_range_self n)
  obtain ⟨k,y,g,hk,hy,hl,hg⟩ := Pieces.compact_rellich hc (fun n => (r n).val)
    (fun n => (r n).grad) (max B (C / (alpha d / 2))) (fun n => (r n).sob) hs
    (fun n => ⟨(hm n).trans (le_max_left _ _),fun a =>
      (grad_bound hf.1.1.1 (r n) a).trans ((div_le_div_of_nonneg_right (hb n)
        (half_pos (alpha_pos d)).le).trans (le_max_right _ _))⟩)
  have he := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (r (k n)).val)
    (fun n => (r (k n)).sob.1) y hy.1).mpr hl
  have hy0 : hy.1.toLp y = 0 := tendsto_nhds_unique he (ht.comp hk.tendsto_atTop)
  have hy' : y =ᵐ[volume] 0 := by
    have h := hy.1.coeFn_toLp
    rw [hy0] at h
    exact h.symm.trans (Lp.coeFn_zero ..)
  have hg' (a) : g a =ᵐ[volume] 0 := by
    have h : WeakPartial (axis (d := d) a) y (g a) := (hy.2 a).2
    refine ae_eq_of_integral_contDiff_smul_eq h.2.1 locallyIntegrable_zero ?_
    intro φ hφ hcφ
    rw [h.2.2 φ hφ hcφ]
    have hz : (∫ x, (fderiv ℝ φ x (axis (d := d) a)) • y x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hy'] with x hx
      simp [hx]
    simp [hz]
  refine ⟨k,hk,fun u => ?_⟩
  have ht' (a) : Tendsto (fun n => ∫ x, ⟪Closure.testVec F x (u.grad a x),
      (r (k n)).grad a x⟫_ℝ) atTop (𝓝 0) := by
    have h := Closure.weak_real (fun n => ((r (k n)).sob.2 a).1) (hy.2 a).1 (hg a)
      ((square_of_sob hf.1.1.1).test (u.sob.2 a).1) MeasurableSet.univ.nullMeasurableSet
    have hz : (∫ x, ⟪Closure.testVec F x (u.grad a x), g a x⟫_ℝ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hg' a] with x hx
      simp [hx]
    simpa only [setIntegral_univ,show (whole d).vol = volume from rfl,hz] using h
  simp_rw [form_test hf.1.1.1]
  simpa using tendsto_finsetSum Finset.univ (fun a _ => ht' a)

namespace OrderedFamily

variable {a : ℕ → ℝ} {w : ℕ → Wave F}

/-- Parseval also holds for the quadratic form. Together with the finite
remainder identity this gives convergence in the form norm. -/
theorem energy_parseval (hw : OrderedFamily a w) (ha : Levels F a)
    (hf : Minimizes (whole d) F) (hj : 1 ≤ j) (u : Wave F) :
    HasSum (fun i => a i * ‖mass (w i) u‖ ^ 2) (orbitalCost F u.grad) := by
  let f (i : ℕ) := a i * ‖mass (w i) u‖ ^ 2
  have hn (i) : 0 ≤ f i := mul_nonneg ((w i).cost_nonneg.trans_eq (hw.cost i)) (sq_nonneg _)
  have hsum : Summable f := by
    refine summable_of_sum_le hn (c := orbitalCost F u.grad) (fun s => ?_)
    obtain ⟨r,_,_,he,_⟩ := hw.remainder hf.1.1.1 u s
    exact sub_nonneg.mp (r.cost_nonneg.trans_eq he)
  choose r hr hp hq ho using fun n => hw.remainder hf.1.1.1 u (Finset.range n)
  have ht : Tendsto (fun n => (r n).l2) atTop (𝓝 0) := by
    simp_rw [hr]
    simpa only [sub_self] using (hw.expansion ha hf hj u).tendsto_sum_nat.const_sub u.l2
  obtain ⟨k,hk,hlim⟩ := form_subsequence hf hj r ht
    (C := orbitalCost F u.grad) (fun n =>
      (hq n).trans_le (sub_le_self _ (Finset.sum_nonneg fun i _ => hn i)))
  have he (n) : RCLike.re (form u (r n)) = orbitalCost F (r n).grad := by
    have h := ho n (r n) (fun i hi => (hp n i).trans (ite_eq_left hi))
    rw [← form_conj (r n) u, ← h, form_conj, form_self, RCLike.re_to_complex,
      Complex.ofReal_re]
  have h0 : Tendsto (fun n => orbitalCost F u.grad - ∑ i ∈ Finset.range (k n), f i)
      atTop (𝓝 0) := by
    refine (hlim u).congr fun n => ?_
    exact (he _).trans (hq _)
  have h := (hsum.hasSum.tendsto_sum_nat.comp hk.tendsto_atTop).const_sub (orbitalCost F u.grad)
  have heq := sub_eq_zero.mp (tendsto_nhds_unique h h0)
  rw [heq]
  exact hsum.hasSum

end OrderedFamily
end RoundDrop.Variational
