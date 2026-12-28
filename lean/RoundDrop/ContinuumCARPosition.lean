-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ContinuumCARBasic

@[expose] public section
noncomputable section
namespace RoundDrop.Fermions.Continuum

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X} [SigmaFinite μ] {n : ℕ}

/-! Bounded, real position multipliers and the first-coordinate projection. -/

structure Weight (X : Type) [MeasurableSpace X] where
  val : X → ℝ
  meas : Measurable val
  range : ∀ x, val x ∈ Set.Icc (0 : ℝ) 1

namespace Weight

variable (w : Weight X)

lemma bound (x : X) (v : H) : ‖(w.val x : ℂ) • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.range x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (w.range x).2

lemma mul_mem {ν : Measure X} (f : Lp H 2 ν) :
    MemLp (fun x => (w.val x : ℂ) • f x) 2 ν := by
  exact (Lp.memLp f).of_le
    (w.meas.complex_ofReal.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => w.bound x _)

def act {ν : Measure X} (f : Lp H 2 ν) : Lp H 2 ν := (w.mul_mem f).toLp _

lemma act_ae {ν : Measure X} (f : Lp H 2 ν) :
    ∀ᵐ x ∂ν, w.act f x = (w.val x : ℂ) • f x := (w.mul_mem f).coeFn_toLp

lemma act_le {ν : Measure X} (f : Lp H 2 ν) : ‖w.act f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [w.act_ae f] with x hx
  rw [hx]
  exact w.bound x _

lemma act_inner {ν : Measure X} (f g : Lp H 2 ν) :
    ⟪w.act f, g⟫_ℂ = ⟪f, w.act g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [w.act_ae f, w.act_ae g] with x hx hy
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

omit [SigmaFinite μ] in
lemma act_trace (u : Lp ℂ 2 μ) :
    ⟪u, w.act u⟫_ℂ = ((∫ z, w.val z * ‖u z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [w.act_ae u] with x hx
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp

def atSlot (i : Fin n) : Weight (Fin n → X) where
  val x := w.val (x i)
  meas := w.meas.comp (measurable_pi_apply _)
  range x := w.range (x i)

abbrev slot (i : Fin n) (f : Wave μ H n) : Wave μ H n := (w.atSlot i).act f

lemma slot_ae (i : Fin n) (f : Wave μ H n) :
    ∀ᵐ x ∂product μ n, w.slot i f x = (w.val (x i) : ℂ) • f x :=
  (w.atSlot i).act_ae f

lemma slot_inner (i : Fin n) (f g : Wave μ H n) :
    ⟪w.slot i f, g⟫_ℂ = ⟪f, w.slot i g⟫_ℂ := (w.atSlot i).act_inner f g

lemma slot_zero (u : Lp ℂ 2 μ) (f : Wave μ H n) :
    w.slot 0 (tensor u f) = tensor (w.act u) f := by
  apply Lp.ext
  have ht : ∀ᵐ x ∂product μ (n+1), w.act u (x 0) = (w.val (x 0) : ℂ) • u (x 0) :=
    (split_mp μ n).quasiMeasurePreserving.fst.ae (w.act_ae u)
  filter_upwards [w.slot_ae 0 (tensor u f), tensor_ae u f, tensor_ae (w.act u) f, ht]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_eq_mul, mul_smul]

lemma slot_succ (i : Fin n) (u : Lp ℂ 2 μ) (f : Wave μ H n) :
    w.slot i.succ (tensor u f) = tensor u (w.slot i f) := by
  apply Lp.ext
  have ht : ∀ᵐ x ∂product μ (n+1), w.slot i f (fun k => x k.succ) =
      (w.val (x i.succ) : ℂ) • f (fun k => x k.succ) :=
    (split_mp μ n).quasiMeasurePreserving.snd.ae (w.slot_ae i f)
  filter_upwards [w.slot_ae i.succ (tensor u f), tensor_ae u f, tensor_ae u (w.slot i f), ht]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_comm]

lemma contract_zero [CompleteSpace H] (u : Lp ℂ 2 μ) (f : Wave μ H (n+1)) :
    contract u (w.slot 0 f) = contract (w.act u) f := by
  apply ext_inner_left ℂ
  intro g
  rw [← tensor_contract, ← tensor_contract, ← w.slot_zero, ← (w.atSlot 0).act_inner]

lemma contract_succ [CompleteSpace H] (i : Fin n) (u : Lp ℂ 2 μ) (f : Wave μ H (n+1)) :
    contract u (w.slot i.succ f) = w.slot i (contract u f) := by
  apply ext_inner_left ℂ
  intro g
  rw [← tensor_contract, ← w.slot_inner, w.slot_succ, tensor_contract, w.slot_inner]

def deviation (c : ℝ) (f : Wave μ H n) : Wave μ H n :=
  (∑ i, w.slot i f) - (c : ℂ) • f

lemma deviation_ae (c : ℝ) (f : Wave μ H n) :
    ∀ᵐ x ∂product μ n, w.deviation c f x =
      (((∑ i, w.val (x i)) - c : ℝ) : ℂ) • f x := by
  unfold deviation
  filter_upwards [Lp.coeFn_sub (∑ i, w.slot i f) ((c : ℂ) • f), Lp.coeFn_smul (c : ℂ) f,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => w.slot i f),
    ae_all_iff.mpr (fun i => w.slot_ae i f)] with x h1 h2 h3 h4
  simp only [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, Complex.ofReal_sub,
    Complex.ofReal_sum, sub_smul, Finset.sum_smul]

lemma anti_deviation (c : ℝ) {f : Wave μ H (n+1)} (hf : Antisymmetric μ f) :
    Antisymmetric μ (w.deviation c f) := by
  intro i j hij
  filter_upwards [w.deviation_ae c f, (swap_mp μ i j).quasiMeasurePreserving.ae
    (w.deviation_ae c f), hf i j hij] with x h1 h2 h3
  rw [h2, h1, h3, smul_neg]
  simp only [Function.comp_apply, Equiv.sum_comp (Equiv.swap i j) (fun k => w.val (x k))]

lemma slot_pair {f g : Wave μ H (n+1)} (hf : Antisymmetric μ f) (hg : Antisymmetric μ g)
    (i : Fin (n+1)) : ⟪g, w.slot i f⟫_ℂ = ⟪g, w.slot 0 f⟫_ℂ := by
  by_cases hi : i = 0
  · rw [hi]
  have h : swapOp i 0 (w.slot i f) = -w.slot 0 f := by
    apply Lp.ext
    filter_upwards [swap_ae i 0 (w.slot i f), (swap_mp μ i 0).quasiMeasurePreserving.ae
      (w.slot_ae i f), hf i 0 hi, Lp.coeFn_neg (w.slot 0 f), w.slot_ae 0 f]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, Pi.neg_apply, h5, smul_neg, Function.comp_apply, Equiv.swap_apply_left]
  have H' := (swapOp i 0).inner_map_map g (w.slot i f)
  rw [h, anti_swap hg hi, inner_neg_left, inner_neg_right, neg_neg] at H'
  exact H'.symm

lemma moment {f : Wave μ H (n+1)} (hf : Antisymmetric μ f) (c : ℝ) :
    let g := w.deviation c f
    ‖g‖ ^ 2 = (n+1 : ℝ) * RCLike.re ⟪g, w.slot 0 f⟫_ℂ - c * RCLike.re ⟪g,f⟫_ℂ := by
  intro g
  have h : ⟪g,g⟫_ℂ = (n+1 : ℂ) * ⟪g, w.slot 0 f⟫_ℂ - (c : ℂ) * ⟪g,f⟫_ℂ := by
    have hg : Antisymmetric μ g := w.anti_deviation c hf
    change ⟪g, (∑ i, w.slot i f) - (c : ℂ) • f⟫_ℂ = _
    rw [inner_sub_right, inner_sum, inner_smul_right]
    simp [w.slot_pair hf hg]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h]
  simp [Complex.mul_re]

end Weight

variable [CompleteSpace H] {e : Fin (n+1) → Lp ℂ 2 μ}

/-- The occupied-space projection in just the first coordinate. -/
def project (e : Fin (n+1) → Lp ℂ 2 μ) (f : Wave μ H (n+1)) : Wave μ H (n+1) :=
  ∑ i, tensor (e i) (contract (e i) f)

lemma project_pair (e : Fin (n+1) → Lp ℂ 2 μ) (f g : Wave μ H (n+1)) :
    ⟪project e f, g⟫_ℂ = ∑ i, ⟪contract (e i) f, contract (e i) g⟫_ℂ := by
  simp only [project, sum_inner, tensor_contract]

lemma project_inner (e : Fin (n+1) → Lp ℂ 2 μ) (f g : Wave μ H (n+1)) :
    ⟪project e f, g⟫_ℂ = ⟪f, project e g⟫_ℂ := by
  rw [project_pair, project, inner_sum]
  simp only [contract_tensor]

lemma contract_project (he : Orthonormal ℂ e) (i : Fin (n+1)) (f : Wave μ H (n+1)) :
    contract (e i) (project e f) = contract (e i) f := by
  apply ext_inner_left ℂ
  intro g
  rw [← tensor_contract, project, inner_sum]
  simp [tensor_inner, orthonormal_iff_ite.mp he]

lemma project_project (he : Orthonormal ℂ e) (f : Wave μ H (n+1)) :
    project e (project e f) = project e f := by
  unfold project
  exact Finset.sum_congr rfl fun i _ => congrArg (tensor (e i)) (contract_project he i f)

lemma project_diag (he : Orthonormal ℂ e) (f : Wave μ H (n+1)) :
    RCLike.re ⟪f, project e f⟫_ℂ = ‖project e f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), project_inner, project_project he]

lemma project_norm (he : Orthonormal ℂ e) (f : Wave μ H (n+1)) :
    ‖project e f‖ ^ 2 = ∑ i, ‖contract (e i) f‖ ^ 2 := by
  rw [← project_diag he, ← project_inner, project_pair]
  simp only [map_sum, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

lemma remainder_norm (he : Orthonormal ℂ e) (f : Wave μ H (n+1)) :
    ‖f - project e f‖ ^ 2 = ‖f‖ ^ 2 - ‖project e f‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), project_diag he]
  ring

lemma project_le (he : Orthonormal ℂ e) (f : Wave μ H (n+1)) :
    ‖project e f‖ ≤ ‖f‖ := by
  have h := sq_nonneg ‖f - project e f‖
  rw [remainder_norm he] at h
  exact le_of_sq_le_sq (sub_nonneg.mp h) (norm_nonneg _)

lemma project_tail (w : Weight X) (e : Fin (n+1) → Lp ℂ 2 μ) (f : Wave μ H (n+1))
    (i : Fin n) : project e (w.slot i.succ f) = w.slot i.succ (project e f) := by
  apply ext_inner_right ℂ
  intro g
  rw [w.slot_inner, project_pair, project_pair]
  simp only [w.contract_succ, w.slot_inner]

lemma project_inside (he : Orthonormal ℂ e) (f : Wave μ H (n+1)) :
    inside μ f e = (n+1 : ℝ) * ‖project e f‖ ^ 2 := by
  rw [inside, project_norm he]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← int_sq]
  apply integral_congr_ae
  filter_upwards [contract_ae (e i) f] with y hy
  rw [hy]

end RoundDrop.Fermions.Continuum
