-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityHigh

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {u : Orbitals d} {p : Direction}

lemma coefficient_identity (h : u.IsState) (hp : ‖p‖ = 1) (a : Mode d)
    (g : Scalar d) (T : Wave d →L[ℂ] Wave d) {e : Wave d} (he : Integrable (⇑e) volume)
    (hm : ∀ᵐ ξ ∂volume, symbol a ξ • (𝓕 e : Wave d) ξ =
      cut a ξ • (𝓕 e : Wave d) ξ + g ξ • (𝓕 e : Wave d) ξ +
      (high ξ : ℂ) • (𝓕 (T e) : Wave d) ξ) (k : ℕ) :
    (amplitude h a e - response h (both p (cut a) e) - response h (both p g e)) k =
      (Real.sqrt (u.ν k) : ℂ) * ⟪hot h k,T e⟫_ℂ := by
  change (Real.sqrt (u.ν k) : ℂ) * ⟪component h a k,e⟫_ℂ -
    response h (both p (cut a) e) k - response h (both p g e) k = _
  rw [response_apply,response_apply,← mul_sub,← mul_sub]
  congr 1
  rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add', ← Lp.inner_fourier_eq (component h a k),
    ← Lp.inner_fourier_eq (hot h k), hot, FourierTransform.fourier_fourierInv_eq]
  simp only [L2.inner_def]
  rw [← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    ← integral_add (L2.integrable_inner _ _) ((L2.integrable_inner _ _).add (L2.integrable_inner _ _))]
  apply integral_congr_ae
  filter_upwards [component_ae h a k,both_ae hp (cut a) he,both_ae hp g he,
    (highMem h k).coeFn_toLp,hm] with ξ hx hc hg hh ht
  have hw : u.weighted high k ξ = (high ξ : ℂ) • hat h k ξ := by
    rw [u.weighted_eq h,Complex.coe_smul]
    rfl
  rw [hx,hc,hg,hh,hw,inner_smul_left,starRingEnd_self_apply,← inner_smul_right,
    ht,inner_add_right,inner_add_right,inner_smul_left,Complex.conj_ofReal]
  simp only [inner_smul_right]
  abel

lemma both_uniform (h : u.IsState) (hp : ‖p‖ = 1) (g : Scalar d)
    {n : ℕ} {e : Fin n → Wave d} (ho : Orthonormal ℂ e)
    {x : Space d} {w : ℝ} (he : ∀ i, Supported (e i) x w) :
    (∑ i, ‖response h (both p g (e i))‖^2) ≤
      4 * (volume.real (Metric.ball (0 : Space d) w) * ‖g‖^2) := by
  have hb {z : Spinor} (hz : ‖z‖ = 1) := uniform_packet
    (A := fun _ => response h) (x := fun _ => x) (z := fun _ => z)
    g w (fun _ => hz) (fun _ => response_bound h) 0 e ho he
  simp only [both,map_add]
  refine (Finset.sum_le_sum fun i _ => sq_add_le
    (response h (packet (spin p) g (e i))) (response h (packet (spin (-p)) g (e i)))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [hb (spin_unit hp),hb (spin_unit (spin_neg hp))]

variable {U : ℕ → Orbitals d} {x : ℕ → Space d} {P : ℕ → Direction}

theorem truncation (ha : Approximation d) (h : ∀ n, (U n).IsState) (hd : Clean U x)
    (hp : ∀ n, ‖P n‖ = 1) (a : Mode d) : Truncated h x P a := by
  intro w hw
  let V := volume.real (Metric.ball (0 : Space d) w)
  have hv : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hw).ne' measure_ball_ne_top
  let Y := fun k e => amplitude (h k) a e - response (h k) (both (P k) (cut a) e)
  let S (k : ℕ) : Set ℝ := {b | 0 ≤ b ∧ ∀ n, ∀ e : Fin n → Wave d, Orthonormal ℂ e →
    (∀ i, Supported (e i) (x k) w) → (∑ i, ‖Y k (e i)‖^2) ≤ b}
  have approx (δ : ℝ) (hδ : 0 < δ) : ∃ b : ℕ → ℝ, (∀ k, b k ∈ S k) ∧
      Tendsto b atTop (𝓝 δ) := by
    obtain ⟨g,T,R,hg,hr,ht,heq⟩ := ha a (δ/(8*V)) (by positivity)
    let b := fun k => 2 * (‖T.adjoint‖^2 * (U k).defect (Metric.ball (x k) (w+R))) + δ
    refine ⟨b,fun k => ?_,?_⟩
    · have hn : 0 ≤ (U k).defect (Metric.ball (x k) (w+R)) :=
        integral_nonneg_of_ae (ae_restrict_of_ae (h k).defects_integrable.2)
      refine ⟨by unfold b; positivity, fun n e ho he => ?_⟩
      let W i := response (h k) (both (P k) g (e i))
      have hb := hot_trace (h k) ho T (fun i => ht _ _ _ (he i))
        (fun i => Y k (e i) - W i) (fun i => coefficient_identity (h k) (hp k) a g T
          (test_l1 Metric.isOpen_ball.measurableSet measure_ball_ne_top (he i)) (heq (e i)))
      have hc : (∑ i, ‖W i‖^2) ≤ 4 * (V * ‖g‖^2) := both_uniform (h k) (hp k) g ho he
      have hl (i) : ‖Y k (e i)‖^2 ≤ 2 * ‖Y k (e i) - W i‖^2 + 2 * ‖W i‖^2 := by
        simpa only [sub_add_cancel] using sq_add_le (Y k (e i) - W i) (W i)
      refine (Finset.sum_le_sum fun i _ => hl i).trans ?_
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
        (by linarith only [hc,(le_div_iff₀ (by positivity : 0 < 8 * V)).mp hg])
    · simpa only [mul_zero,zero_add] using
        (((hd (w+R) (by positivity)).const_mul (‖T.adjoint‖^2)).const_mul 2).add_const δ
  have hb (k) : BddBelow (S k) := ⟨0,fun _ h => h.1⟩
  have hn (k) : (S k).Nonempty := by
    obtain ⟨b,hb',_⟩ := approx 1 one_pos
    exact ⟨_,hb' k⟩
  have hr (k) : sInf (S k) ∈ S k := by
    refine ⟨le_csInf (hn k) (fun _ h => h.1),fun n e ho he =>
      le_csInf (hn k) (fun _ h => h.2 n e ho he)⟩
  refine ⟨_,?_,hr⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b,hb',ht⟩ := approx (ε/2) (half_pos hε)
  filter_upwards [ht.eventually_lt_const (half_lt_self hε)] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hr k).1]
  exact (csInf_le (hb k) (hb' k)).trans_lt hk

end Rigidity
end RoundDrop
