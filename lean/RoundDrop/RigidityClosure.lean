-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityPacket
public import RoundDrop.RigidityDense

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {E : Type} [NormedAddCommGroup E]

lemma sq_add_le (v w : E) : ‖v+w‖^2 ≤ 2 * ‖v‖^2 + 2 * ‖w‖^2 := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2,
    sq_nonneg (‖v‖ - ‖w‖)]

lemma shift_ball (x y : Space d) (r : ℝ) (g : Space d → ℝ) :
    (∫ t in Metric.ball x r, g (t+y)) = ∫ t in Metric.ball (x+y) r, g t := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_add_right_eq_self ((Metric.ball (x+y) r).indicator g) y]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp [Set.indicator,Metric.mem_ball]

lemma vol_ball_eq (x : Space d) (r : ℝ) :
    volume.real (Metric.ball x r) = volume.real (Metric.ball (0 : Space d) r) := by
  simpa using (shift_ball 0 x r (fun _ => 1)).symm

lemma ball_subset (x y : Space d) (r : ℝ) :
    Metric.ball (x+y) r ⊆ Metric.ball x (r+‖y‖) := by
  intro t ht
  have hd : dist (x+y) x = ‖y‖ := by simp [dist_eq_norm]
  exact (dist_triangle t (x+y) x).trans_lt (add_lt_add_of_lt_of_le ht hd.le)

variable [InnerProductSpace ℂ E]
  {A : ℕ → Wave d →L[ℂ] E} {z : ℕ → Spinor} {x : ℕ → Space d}

def rowMass (A : Wave d →L[ℂ] E) (z : Spinor) (f : Scalar d) (x : Space d) (r : ℝ) :=
  ∫ y in Metric.ball x r, ‖A (row z y f)‖^2

lemma row_int (A : Wave d →L[ℂ] E) {z : Spinor} (hz : ‖z‖ = 1)
    (f : Scalar d) (x : Space d) (r : ℝ) :
    IntegrableOn (fun y => ‖A (row z y f)‖^2) (Metric.ball x r) volume :=
  (row_mem A hz f measure_ball_ne_top).integrable_norm_pow (p := 2) (by decide)

lemma row_nonneg (A : Wave d →L[ℂ] E) (z : Spinor) (f : Scalar d) (x : Space d) (r : ℝ) :
    0 ≤ rowMass A z f x r := integral_nonneg fun _ => sq_nonneg _

lemma row_add (A : Wave d →L[ℂ] E) {z : Spinor} (hz : ‖z‖ = 1)
    (f g : Scalar d) (x : Space d) (r : ℝ) :
    rowMass A z (f+g) x r ≤ 2 * rowMass A z f x r + 2 * rowMass A z g x r := by
  unfold rowMass
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((row_int A hz f x r).const_mul _) ((row_int A hz g x r).const_mul _)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (((row_int A hz f x r).const_mul _).add ((row_int A hz g x r).const_mul _))
  filter_upwards with y
  simp only [map_add]
  exact sq_add_le _ _

def Quiet (A : ℕ → Wave d →L[ℂ] E) (z : ℕ → Spinor) (x : ℕ → Space d) (f : Scalar d) :=
  ∀ r : ℝ, 0 < r → Tendsto (fun n => rowMass (A n) (z n) f (x n) r) atTop (𝓝 0)

def quietSpace (A : ℕ → Wave d →L[ℂ] E) (x : ℕ → Space d) (hz : ∀ n, ‖z n‖ = 1) :
    Submodule ℂ (Scalar d) where
  carrier := {f | Quiet A z x f}
  zero_mem' := by intro r _; simp [rowMass]
  add_mem' := by
    intro f g hf hg r hr
    refine squeeze_zero (fun n => row_nonneg _ _ _ _ _)
      (fun n => row_add (A n) (hz n) f g (x n) r) ?_
    simpa only [mul_zero,add_zero] using ((hf r hr).const_mul 2).add ((hg r hr).const_mul 2)
  smul_mem' := by
    intro a f hf r hr
    have he (n) : rowMass (A n) (z n) (a • f) (x n) r =
        ‖a‖^2 * rowMass (A n) (z n) f (x n) r := by
      simp only [rowMass,map_smul,norm_smul,mul_pow,integral_const_mul]
    simp_rw [he]
    simpa only [mul_zero] using (hf r hr).const_mul (‖a‖^2)

lemma Quiet.shift (hz : ∀ n, ‖z n‖ = 1) {f : Scalar d} (hf : Quiet A z x f) (y : Space d) :
    Quiet A z x (modulate y f) := by
  intro r hr
  refine squeeze_zero (fun n => row_nonneg _ _ _ _ _) (fun n => ?_)
    (hf (r + ‖y‖) (by positivity))
  unfold rowMass
  simp_rw [row_shift]
  rw [shift_ball (x n) y r (fun t => ‖A n (row (z n) t f)‖^2)]
  exact setIntegral_mono_set (row_int (A n) (hz n) f _ _)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (ball_subset _ _ _))

/-- Move from the low square-root kernel to any L² symbol on the Fermi
ball, uniformly for contractions and moving spin axes and centers. -/
theorem Quiet.band (hz : ∀ n, ‖z n‖ = 1) (ha : ∀ n v, ‖A n v‖ ≤ ‖v‖)
    (hl : Quiet A z x (L d)) {f : Scalar d} (hf : ∀ᵐ ξ ∂volume, ξ ∉ seaBand d → f ξ = 0) :
    Quiet A z x f := by
  have hmem : f ∈ closure (quietSpace A x hz : Set (Scalar d)) :=
    dense_low (quietSpace A x hz) (hl.shift hz) hf
  intro r hr
  let V := volume.real (Metric.ball (0 : Space d) r)
  have hv : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : ∀ᶠ b : ℝ in 𝓝 0, 2 * (V * b^2) < ε/2 := by
    have ht : Continuous (fun b : ℝ => 2 * (V * b^2)) := by fun_prop
    exact (ht.tendsto 0).eventually_lt_const (by simpa using half_pos hε)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hsmall
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  have hdist : 2 * (V * ‖f-g‖^2) < ε/2 :=
    hδ' (by rw [Real.dist_eq,sub_zero,abs_norm,← dist_eq_norm]; exact hd)
  have hq : Quiet A z x g := hg
  filter_upwards [(hq r hr).eventually_lt_const (show 0 < ε/4 by positivity)] with n hn
  have hb : rowMass (A n) (z n) (f-g) (x n) r ≤ V * ‖f-g‖^2 := by
    have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (x n) r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    refine (integral_mono (row_int (A n) (hz n) (f-g) _ _)
      (integrable_const (‖f-g‖^2)) (fun y =>
        pow_le_pow_left₀ (norm_nonneg _) ((ha n _).trans_eq (row_norm _ (hz n) y _)) 2)).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,vol_ball_eq]
  have hc := row_add (A n) (hz n) (f-g) g (x n) r
  rw [sub_add_cancel] at hc
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (row_nonneg _ _ _ _ _)]
  linarith only [hc,hb,hn,hdist]

end Rigidity
end RoundDrop
