-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityLeak

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim}

def tail (d : Dim) (r : ℝ) :=
  ∫ t in (Metric.ball (0 : Space d) r)ᶜ, ‖lowKernel (0-t)‖^2

def cap (d : Dim) := (∫ ξ : Space d, ‖(low ξ : ℂ)‖)^2

lemma cap_bound (t : Space d) : ‖lowKernel t‖^2 ≤ cap d := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [lowKernel,Real.fourierInv_eq']
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_smul, Complex.norm_exp_ofReal_mul_I,one_mul]

lemma tail_zero (d : Dim) : Tendsto (tail d) atTop (𝓝 0) := by
  have he : (⋂ r : ℝ, (Metric.ball (0 : Space d) r)ᶜ) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun x hx => Set.mem_iInter.mp hx (dist x 0 + 1) (Metric.mem_ball.mpr (lt_add_one _))
  have hi := (low_kernel_test (0 : Space d)).1.integrable_norm_pow (p := 2) (by decide)
  have ht := tendsto_setIntegral_of_antitone
    (s := fun r : ℝ => (Metric.ball (0 : Space d) r)ᶜ)
    (fun _ => Metric.isOpen_ball.measurableSet.compl)
    (fun _ _ h => Set.compl_subset_compl.mpr (Metric.ball_subset_ball h))
    ⟨0,hi.integrableOn⟩
  rw [he,setIntegral_empty] at ht
  exact ht

lemma shifted_tail (y : Space d) (r : ℝ) :
    (∫ t in (Metric.ball y r)ᶜ, ‖lowKernel (y-t)‖^2) = tail d r := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet.compl,tail,
    ← integral_indicator Metric.isOpen_ball.measurableSet.compl,
    ← integral_add_right_eq_self ((Metric.ball (0 : Space d) r)ᶜ.indicator
      (fun t => ‖lowKernel (0-t)‖^2)) (-y)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Set.indicator,Set.mem_compl_iff,Metric.mem_ball,dist_eq_norm,← sub_eq_add_neg]
  simp [sub_eq_add_neg,add_comm]

lemma leak_bound {u : Orbitals d} (h : u.IsState) {p : Direction} (hp : ‖p‖ ≤ 1)
    {x y : Space d} {w : ℝ} (hy : y ∈ Metric.ball x w) (r : ℝ) :
    leak u p y ≤ cap d * (∫ t in Metric.ball x (r+w), err u p t) + 4 * tail d r := by
  have hi := leak_int h hp y
  unfold leak
  rw [← integral_add_compl (Metric.isOpen_ball (x := y) (ε := r)).measurableSet hi]
  apply add_le_add
  · rw [← integral_const_mul]
    have hi' : IntegrableOn (fun t => cap d * err u p t) (Metric.ball x (r+w)) volume :=
      (err_int h p x (r+w)).const_mul (cap d)
    refine le_trans ?_ (setIntegral_mono_set hi' (Eventually.of_forall fun _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Eventually.of_forall fun t ht =>
        (dist_triangle t y x).trans_lt (add_lt_add ht hy)))
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _)
      (sq_nonneg _)) (hi'.mono_set (fun t ht => (dist_triangle t y x).trans_lt (add_lt_add ht hy)))
      (Eventually.of_forall fun t => mul_le_mul_of_nonneg_right (cap_bound _) (sq_nonneg _))
  rw [← shifted_tail y,← integral_const_mul]
  have hk := (low_kernel_test y).1.integrable_norm_pow (p := 2) (by decide)
  apply integral_mono_ae hi.integrableOn (hk.const_mul 4).integrableOn
  filter_upwards [ae_restrict_of_ae (err_bound h hp)] with t ht
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (mul_comm _ _)

variable {u : ℕ → Orbitals d} {p : ℕ → Direction} {x : ℕ → Space d}

def Clean (u : ℕ → Orbitals d) (x : ℕ → Space d) :=
  ∀ r : ℝ, 0 < r → Tendsto (fun n => (u n).defect (Metric.ball (x n) r)) atTop (𝓝 0)

def Aligned (u : ℕ → Orbitals d) (x : ℕ → Space d) (p : ℕ → Direction) :=
  ∀ r : ℝ, 0 < r → Tendsto
    (fun n => ∫ t in Metric.ball (x n) r, err (u n) (p n) t) atTop (𝓝 0)

theorem Aligned.leak_small (he : Aligned u x p) (hs : ∀ n, (u n).IsState)
    (hp : ∀ n, ‖p n‖ ≤ 1) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ Metric.ball (x n) w, leak (u n) (p n) y ≤ ε := by
  obtain ⟨r,hr,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tail_zero d).eventually_lt_const (show 0 < ε/8 by positivity))).exists
  have h := (he (r+w) (by positivity)).const_mul (cap d)
  filter_upwards [h.eventually_lt_const (show cap d * 0 < ε/2 by rw [mul_zero]; positivity)]
    with n hn y hy
  exact (leak_bound (hs n) (hp n) hy r).trans (by linarith only [hn,ht])

theorem quiet_low {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : ℕ → Wave d →L[ℂ] E) {z : ℕ → Spinor} (hz : ∀ n, ‖z n‖ = 1)
    (hs : ∀ n, (u n).IsState) (hd : Clean u x) (he : Aligned u x p) (hp : ∀ n, ‖p n‖ ≤ 1)
    (hb : ∀ n, ∀ᵐ y ∂volume,
      ‖A n (row (z n) y (L d))‖^2 ≤ (u n).defects y + 2 * leak (u n) (p n) y) :
    Quiet A z x (L d) := by
  intro w hw
  let V := volume.real (Metric.ball (0 : Space d) w)
  have hv : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := ε/(4*(V+1))
  have hpos : 0 < b := by unfold b; positivity
  have hb' : b * (4*(V+1)) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [he.leak_small hs hp hw hpos, (hd w hw).eventually_lt_const
    (show 0 < ε/2 by positivity)] with n hn ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (row_nonneg _ _ _ _ _)]
  have : IsFiniteMeasure (volume.restrict (Metric.ball (x n) w)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hi : IntegrableOn (fun _ => 2*b) (Metric.ball (x n) w) volume := integrable_const _
  have hi' := (hs n).defects_integrable.1
  refine lt_of_le_of_lt (integral_mono_ae (row_int (A n) (hz n) (L d) (x n) w)
    (hi'.integrableOn.add hi) ?_) ?_
  · filter_upwards [ae_restrict_of_ae (hb n),ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with y hy hmem
    exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hn _ hmem) (by norm_num)))
  simp only [Pi.add_apply]
  rw [integral_add hi'.integrableOn hi, setIntegral_const,smul_eq_mul,vol_ball_eq]
  unfold defect at ht
  unfold V at *
  linarith only [ht,hb',hpos]

end Rigidity
end RoundDrop
