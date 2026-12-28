-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityControl

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {n : ℕ} {E : Type} [NormedAddCommGroup E]

/-- Hilbert-Schmidt error on each moving ball, uniform in the finite test rank. -/
def Small (x : ℕ → Space d) (V : ℕ → Wave d → E) :=
  ∀ w : ℝ, 0 < w → ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ k, 0 ≤ t k ∧
    ∀ n : ℕ, ∀ e : Fin n → Wave d, Orthonormal ℂ e →
      (∀ i, ∀ᵐ y ∂volume, y ∉ Metric.ball (x k) w → e i y = 0) →
      (∑ i, ‖V k (e i)‖^2) ≤ t k

def TraceSmall (x : ℕ → Space d) (q : ℕ → Wave d → ℝ) :=
  ∀ w : ℝ, 0 < w → ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
    ∀ k, DiagonalTest (Metric.ball (x k) w) (q k) (t k)

variable {x : ℕ → Space d} {U V : ℕ → Wave d → E}

lemma Small.add (hu : Small x U) (hv : Small x V) :
    Small x (fun k e => U k e + V k e) := by
  intro w hw
  obtain ⟨a,ha,ha'⟩ := hu w hw
  obtain ⟨b,hb,hb'⟩ := hv w hw
  refine ⟨fun k => 2*a k + 2*b k, ?_,fun k => ⟨add_nonneg
    (mul_nonneg (by norm_num) (ha' k).1) (mul_nonneg (by norm_num) (hb' k).1),?_⟩⟩
  · simpa using (ha.const_mul 2).add (hb.const_mul 2)
  intro n e ho he
  refine (Finset.sum_le_sum fun i _ => sq_add_le (U k (e i)) (V k (e i))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ((ha' k).2 n e ho he) (by norm_num))
    (mul_le_mul_of_nonneg_left ((hb' k).2 n e ho he) (by norm_num))

lemma Small.squares (h : Small x U) : TraceSmall x (fun k e => ‖U k e‖^2) := by
  intro w hw
  obtain ⟨t,ht,ht'⟩ := h w hw
  exact ⟨t,ht,fun k n e ho he => by
    simpa only [abs_of_nonneg (sq_nonneg (_ : ℝ))] using (ht' k).2 n e ho he⟩

lemma trace_add {p q : ℕ → Wave d → ℝ} (hp : TraceSmall x p) (hq : TraceSmall x q) :
    TraceSmall x (fun k e => p k e + q k e) := by
  intro w hw
  obtain ⟨a,ha,ha'⟩ := hp w hw
  obtain ⟨b,hb,hb'⟩ := hq w hw
  refine ⟨fun n => a n + b n,by simpa using ha.add hb,fun k n e ho he => ?_⟩
  exact (Finset.sum_le_sum fun i _ => abs_add_le (p k (e i)) (q k (e i))).trans
    (by rw [Finset.sum_add_distrib]; exact add_le_add (ha' k n e ho he) (hb' k n e ho he))

lemma trace_sub {p q : ℕ → Wave d → ℝ} (hp : TraceSmall x p) (hq : TraceSmall x q) :
    TraceSmall x (fun k e => p k e - q k e) := by
  have h : TraceSmall x (fun k e => -q k e) := by
    intro w hw
    obtain ⟨b,hb,hb'⟩ := hq w hw
    exact ⟨b,hb,fun k n e ho he => by simp only [abs_neg]; exact hb' k n e ho he⟩
  simpa only [sub_eq_add_neg] using trace_add hp h

lemma Small.perturb {C : ℝ} (h : Small x (fun k e => U k e - V k e))
    (w : ℝ) (hw : 0 < w)
    (hv : ∀ k n, ∀ e : Fin n → Wave d, Orthonormal ℂ e →
      (∀ i, ∀ᵐ y ∂volume, y ∉ Metric.ball (x k) w → e i y = 0) → (∑ i, ‖V k (e i)‖^2) ≤ C) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ k,
      DiagonalTest (Metric.ball (x k) w) (fun e => ‖U k e‖^2 - ‖V k e‖^2) (t k) := by
  obtain ⟨a,ha,ha'⟩ := h w hw
  refine ⟨fun k => a k + 2 * Real.sqrt (a k * C),?_,fun k n e ho he => ?_⟩
  · simpa using ha.add ((ha.mul_const C).sqrt.const_mul 2)
  let b := fun i => ‖U k (e i) - V k (e i)‖
  let c := fun i => ‖V k (e i)‖
  have hb : ∑ i, b i ^ 2 ≤ a k := (ha' k).2 n e ho he
  have hc : ∑ i, c i ^ 2 ≤ C := hv k n e ho he
  have hbc : ∑ i, b i * c i ≤ Real.sqrt (a k * C) := by
    apply Real.le_sqrt_of_sq_le
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ b c).trans
      (mul_le_mul hb hc (Finset.sum_nonneg fun _ _ => sq_nonneg _) (ha' k).1)
  have hi (i) : |‖U k (e i)‖^2 - ‖V k (e i)‖^2| ≤ b i ^ 2 + 2 * (b i * c i) := by
    have h₁ : ‖U k (e i)‖ ≤ b i + c i := by
      simpa [b,c] using norm_add_le (U k (e i) - V k (e i)) (V k (e i))
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [mul_comm]
    refine (mul_le_mul (abs_norm_sub_norm_le (U k (e i)) (V k (e i)))
      (add_le_add h₁ (le_refl ‖V k (e i)‖))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg (U k (e i) - V k (e i)))).trans_eq ?_
    unfold b c
    ring
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add hb (mul_le_mul_of_nonneg_left hbc (by norm_num))

variable [InnerProductSpace ℂ E] [CompleteSpace E] {A : ℕ → Wave d →L[ℂ] E}
  {z : ℕ → Spinor} {f : Scalar d}

lemma Quiet.small (h : Quiet A z x f) (hz : ∀ n, ‖z n‖ = 1) :
    Small x (fun k e => A k (packet (z k) f e)) := by
  intro w hw
  exact ⟨_,h w hw,fun k => ⟨row_nonneg _ _ _ _ _,fun _ _ ho he =>
    packet_trace _ (hz k) f ho Metric.isOpen_ball.measurableSet measure_ball_ne_top he⟩⟩

lemma uniform_packet (f : Scalar d) (w : ℝ) (hz : ∀ n, ‖z n‖ = 1)
    (ha : ∀ k v, ‖A k v‖ ≤ ‖v‖) (k : ℕ) (e : Fin n → Wave d) (ho : Orthonormal ℂ e)
    (he : ∀ i, ∀ᵐ y ∂volume, y ∉ Metric.ball (x k) w → e i y = 0) :
    (∑ i, ‖A k (packet (z k) f (e i))‖^2) ≤ volume.real (Metric.ball (0 : Space d) w) * ‖f‖^2 := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (x k) w)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  refine (packet_trace (A k) (hz k) f ho Metric.isOpen_ball.measurableSet
    measure_ball_ne_top he).trans ?_
  refine (integral_mono (row_int _ (hz k) f _ _) (integrable_const (‖f‖^2)) (fun y =>
    pow_le_pow_left₀ (norm_nonneg _) ((ha k _).trans_eq (row_norm _ (hz k) y _)) 2)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,vol_ball_eq]

end Rigidity
end RoundDrop
