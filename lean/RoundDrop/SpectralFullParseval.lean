-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpectralFullCompact

@[expose] public section
noncomputable section
namespace RoundDrop.Variational

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate
open Ortho Wave

variable {d : Dim} {j : ℕ} {F : Tuple d j} {a : ℕ → ℝ} {w : ℕ → Wave F}

/-- Removing the component along one normalized eigenvector splits the energy. -/
private lemma split_cost (hf : SobolevTuple (whole d) F) {c : ℝ} {x : Wave F}
    (he : Eigen c x) (hx : mass x x = 1) (v : Wave F) :
    orbitalCost F (v.add (x.scale (-mass x v))).grad =
      orbitalCost F v.grad - c * ‖mass x v‖ ^ 2 := by
  let r := v.add (x.scale (-mass x v))
  have hp : mass x r = 0 := by
    unfold r
    rw [mass_add, mass_scale, hx, mul_one, add_neg_cancel]
  have hz : form r x = 0 := by
    rw [← form_conj, sub_eq_zero.mp (he r), hp, mul_zero, map_zero]
  have hrv : form r r = form r v := by
    change form r (v.add (x.scale (-mass x v))) = _
    rw [form_add hf, form_scale, hz, mul_zero, add_zero]
  have hvr : form v r = form r r := by
    rw [← form_conj r v, ← hrv, form_conj]
  change orbitalCost F r.grad = _
  apply Complex.ofReal_injective
  rw [← form_self, ← hvr, Complex.ofReal_sub, Complex.ofReal_mul, ← form_self]
  change form v (v.add (x.scale (-mass x v))) = _
  rw [form_add hf, form_scale, ← form_conj x v, sub_eq_zero.mp (he v), map_mul,
    Complex.conj_ofReal, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  ring

namespace OrderedFamily

variable (hw : OrderedFamily a w)
include hw

/-- Subtracting any finite set of modes preserves the form domain. -/
lemma remainder (hf : SobolevTuple (whole d) F) (u : Wave F) (s : Finset ℕ) :
    ∃ r : Wave F, r.l2 = u.l2 - ∑ i ∈ s, mass (w i) u • (w i).l2 ∧
      (∀ i, mass (w i) r = if i ∈ s then 0 else mass (w i) u) ∧
      orbitalCost F r.grad = orbitalCost F u.grad - (∑ i ∈ s, a i * ‖mass (w i) u‖ ^ 2) ∧
      ∀ v : Wave F, (∀ i ∈ s, mass (w i) v = 0) → form v r = form v u := by
  induction s using Finset.induction_on with
  | empty => exact ⟨u, by simp, by simp, by simp, fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,hp,hq,ht⟩ := ih
    have hc := (hp i).trans (ite_eq_right hi)
    refine ⟨v.add ((w i).scale (-mass (w i) v)), ?_, ?_, ?_, ?_⟩
    · rw [l2_add, l2_scale, hv, hc, neg_smul, Finset.sum_insert hi]
      abel
    · intro k
      rw [mass_add, mass_scale, hp, hw.orth]
      by_cases h : k = i
      · subst k
        simp [hi,hc]
      simp [h]
    · rw [split_cost hf (hw.eigen i) ((hw.orth i i).trans (ite_eq_left rfl)), hq, hc,
        Finset.sum_insert hi, sub_sub, add_comm]
    · intro x hx
      have hz : form x (w i) = 0 := by
        rw [← form_conj, sub_eq_zero.mp (hw.eigen i x), hx i (Finset.mem_insert_self _ _),
          mul_zero, map_zero]
      rw [form_add hf, form_scale, hz, mul_zero, add_zero]
      exact ht x fun k hk => hx k (Finset.mem_insert_of_mem hk)

/-- The next variational level bounds the mass left beyond an initial segment.
The same estimate holds if additional modes have also been removed. -/
theorem tail_bound (ha : Levels F a) (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (u : Wave F) {m : ℕ} {s : Finset ℕ} (hs : Finset.range m ⊆ s) :
    a m * ‖u.l2 - ∑ i ∈ s, mass (w i) u • (w i).l2‖ ^ 2 ≤ orbitalCost F u.grad := by
  obtain ⟨r,hr,hp,hq,_⟩ := hw.remainder hf.1.1 u s
  have ht := (hw.first ha hf hj m).optimal hf hj
  have hperp : Perp ht.1 r := fun i =>
    (hp i.val).trans (ite_eq_left (hs (Finset.mem_range.mpr i.isLt)))
  have h := rayleigh hf hj ht r hperp
  rw [← ha.unique (levels_spec hf hj), Wave.residual, form_self, mass_l2, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re] at h
  rw [← hr]
  refine (sub_nonneg.mp h).trans (hq.trans_le (sub_le_self _ ?_))
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    ((w i).cost_nonneg.trans_eq (hw.cost i)) (sq_nonneg _)

/-- Unconditional L² convergence of the Fourier expansion of every form-domain vector. -/
theorem expansion (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j)
    (u : Wave F) : HasSum (fun i => mass (w i) u • (w i).l2) u.l2 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := hw.unbounded hf hj (orbitalCost F u.grad / ε ^ 2)
  have hpos : 0 < a m := (div_nonneg u.cost_nonneg (sq_nonneg _)).trans_lt hm
  have hlt := (div_lt_iff₀ (pow_pos hε 2)).mp hm
  filter_upwards [eventually_ge_atTop (Finset.range m)] with s hs
  rw [dist_comm, dist_eq_norm]
  by_contra! h
  exact hlt.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2) hpos.le).trans
    (hw.tail_bound ha hf.1 hj u hs))

theorem parseval (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j)
    (u : Wave F) : HasSum (fun i => ‖mass (w i) u‖ ^ 2) (‖u.l2‖ ^ 2) := by
  have ht : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, mass (w i) u • (w i).l2)
      atTop (𝓝 u.l2) := hw.expansion ha hf hj u
  have hp := (Complex.continuous_re.tendsto _).comp (ht.inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := u.l2)))
  rw [inner_l2, mass_l2, Complex.ofReal_re] at hp
  refine hp.congr fun s => ?_
  simp only [Function.comp_apply, sum_inner, inner_smul_left, inner_l2,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.re_sum,
    Complex.ofReal_re]

end OrderedFamily
end RoundDrop.Variational
