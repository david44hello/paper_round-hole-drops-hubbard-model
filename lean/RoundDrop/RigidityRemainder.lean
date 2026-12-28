-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigiditySmooth
public import RoundDrop.RigidityShell

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {b m : Space d → ℂ} {M : ℝ}

lemma blur_limit (h : Average b) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ M) (x : Space d)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => blur b m (s n) x) atTop (𝓝 (m x)) := by
  have he : (∫ t, b t * m x) = m x := by rw [integral_mul_const,h.total,one_mul]
  conv_rhs => rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖b t‖ * M)
    (fun n => (blur_int h.int hm.measurable hb (s n) x).aestronglyMeasurable)
    (h.int.norm.mul_const _) (fun _ => Eventually.of_forall fun t =>
      (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))) ?_
  filter_upwards with t
  have ht : Tendsto (fun n => x+s n • t) atTop (𝓝 x) := by
    simpa using (hs.smul_const t).const_add x
  exact ((hm.tendsto x).comp ht).const_mul (b t)

lemma smooth_limit (h : Average b) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ M) (x : Space d) :
    Tendsto (fun n => smooth b m (scale n) x) atTop (𝓝 (m x)) := by
  have h1 := blur_limit h hm hb x scale_zero
  have h2 := blur_limit h hm hb x (s := fun n => 2*scale n) (by simpa using scale_zero.const_mul 2)
  have h3 := blur_limit h hm hb x (s := fun n => 3*scale n) (by simpa using scale_zero.const_mul 3)
  have he : 3 * m x + (-3) * m x + m x = m x := by ring
  simpa only [he,smooth] using ((h1.const_mul (3:ℂ)).add (h2.const_mul (-3:ℂ))).add h3

def remainder (b m : Space d → ℂ) (n : ℕ) (x : Space d) :=
  (high x : ℂ) * (smooth b m (scale n) x - m x)

lemma rem_meas (h : Average b) (hm : Measurable m) (n : ℕ) :
    Measurable (remainder b m n) := by
  have hh : Continuous (fun x : Space d => (high x : ℂ)) := by unfold high OptimalBalls.kin; fun_prop
  exact hh.measurable.mul ((smooth_meas h hm _).sub hm)

lemma rem_bound (h : Average b) (hm : Measurable m) (hb : ∀ x, ‖m x‖ ≤ M) (hd : Decay m) :
    ∃ C : ℝ, ∀ n x, ‖remainder b m n x‖ ≤ C / (1+‖x‖)^2 := by
  obtain ⟨C,hC,he⟩ := hd
  refine ⟨C * (∫ t, ‖b t‖ * (1+‖t‖)^3),fun n x => ?_⟩
  have hx : 0 ≤ high x := Real.sqrt_nonneg _
  rw [remainder,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,
    smooth_error h hm hb]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hx).trans ?_
  rw [← integral_const_mul, mul_div_right_comm,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => mul_nonneg hx (norm_nonneg _))
    (h.moment.const_mul _) ?_
  filter_upwards with t
  rw [norm_mul,mul_left_comm]
  have ht : ‖scale n • t‖ ≤ ‖t‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos n)]
    exact mul_le_of_le_one_left (norm_nonneg _) (scale_le n)
  refine le_trans (mul_le_mul_of_nonneg_left (he x _) (norm_nonneg _)) ?_
  calc
    _ ≤ ‖b t‖ * (C * (1+‖t‖)^3 / (1+‖x‖)^2) := by gcongr
    _ = _ := by ring

lemma envelope_int (d : Dim) (C : ℝ) :
    Integrable (fun x : Space d => (C / (1+‖x‖)^2)^2) volume := by
  have hd : (Module.finrank ℝ (Space d) : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]
    cases d <;> norm_num [Dim.toNat]
  have hi := (integrable_one_add_norm (μ := (volume : Measure (Space d))) hd).const_mul (C^2)
  refine hi.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity),show (4:ℝ) = ↑(4:ℕ) from by norm_num,Real.rpow_natCast,
    div_pow,← pow_mul,div_eq_mul_inv]

lemma rem_small (h : Average b) (hm : Continuous m) (hb : ∀ x, ‖m x‖ ≤ M) (hd : Decay m) :
    (∀ n, MemLp (remainder b m n) 2 volume) ∧
    Tendsto (fun n => ∫ x, ‖remainder b m n x‖^2) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := rem_bound h hm.measurable hb hd
  have he (n x) : ‖remainder b m n x‖^2 ≤ (C/(1+‖x‖)^2)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hC n x) 2
  have hb' (n) : ∀ᵐ x ∂volume, ‖‖remainder b m n x‖^2‖ ≤ (C/(1+‖x‖)^2)^2 :=
    Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he n x)
  have hr (n) := (rem_meas h hm.measurable n).aestronglyMeasurable (μ := volume)
  refine ⟨fun n => (memLp_two_iff_integrable_sq_norm (hr n)).mpr
    ((envelope_int d C).mono' ((hr n).norm.pow 2) (hb' n)), ?_⟩
  rw [← integral_zero (α := Space d) (μ := volume) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hr n).norm.pow 2)
    (envelope_int d C) hb' ?_
  filter_upwards with x
  have ht := ((smooth_limit h hm hb x).sub_const (m x)).const_mul (high x : ℂ)
  simpa [remainder] using ht.norm.pow 2

end Rigidity
end RoundDrop
