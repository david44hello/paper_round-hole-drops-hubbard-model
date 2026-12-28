-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.Pauli
public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop.SpinFrame

open HubbardCoexistence HubbardFerro HubbardRegion HubbardRegion.Pieces
open MeasureTheory Filter Topology Set NNReal
open scoped ENNReal InnerProductSpace ContDiff BigOperators

/-!
# Single-patch spin-frame phase construction (Lemma 3.1, algebraic and Lipschitz part)

Given a set `D ⊆ Space d` (one patch) and a unit direction field `n : Space d → Direction` on `D`
whose oscillation on `D` is at most `1`, we construct a unit spinor field
`patchSpinor D n : Space d → Spinor` by projecting a canonical base spinor onto the Pauli eigenline
of `n x` and normalizing. On `D` it satisfies:
* `‖χ x‖ = 1`,
* `pauliProject (n x) v = ⟪χ x, v⟫_ℂ • χ x` (and `bloch (χ x) = n x`),
* `‖χ x - χ y‖ ≤ (1 / √3) * ‖n x - n y‖` (hence also `≤ ‖n x - n y‖`),
* Lipschitz on `D` whenever `n` is Lipschitz on `D`,
* constant on `D` whenever `n` is constant on `D`.
-/

section PauliAlgebra

lemma pauliProject_zero_right (n : Direction) :
    pauliProject n 0 = 0 := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [pauliProject_zero]
  · simp [pauliProject_one]

lemma pauliProject_add (n : Direction) (u v : Spinor) :
    pauliProject n (u + v) = pauliProject n u + pauliProject n v := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [PiLp.add_apply, pauliProject_zero]; ring
  · simp only [PiLp.add_apply, pauliProject_one]; ring

lemma pauliProject_sub (n : Direction) (u v : Spinor) :
    pauliProject n (u - v) = pauliProject n u - pauliProject n v := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [PiLp.sub_apply, pauliProject_zero]; ring
  · simp only [PiLp.sub_apply, pauliProject_one]; ring

lemma pauliProject_smul (n : Direction) (c : ℂ) (u : Spinor) :
    pauliProject n (c • u) = c • pauliProject n u := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [PiLp.smul_apply, smul_eq_mul, pauliProject_zero]; ring
  · simp only [PiLp.smul_apply, smul_eq_mul, pauliProject_one]; ring

lemma pauliProject_real_smul (n : Direction) (r : ℝ) (u : Spinor) :
    pauliProject n (r • u) = r • pauliProject n u := by
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), pauliProject_smul]

lemma pauliProject_idem {n : Direction} (hn : ‖n‖ = 1) (v : Spinor) :
    pauliProject n (pauliProject n v) = pauliProject n v := by
  have hn_real : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have h : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using h
  have hn_complex : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal hn_real
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [pauliProject_zero, pauliProject_one]
    linear_combination (v 0 / 4) * hn_complex - (v 0 * (n 1 : ℂ) ^ 2 / 4) * Complex.I_sq
  · simp only [pauliProject_zero, pauliProject_one]
    linear_combination (v 1 / 4) * hn_complex - (v 1 * (n 1 : ℂ) ^ 2 / 4) * Complex.I_sq

/-- Exact norm-squared identity for the difference of two Pauli operators `(1/2)(1 + n·σ)`. -/
theorem pauliProject_sub_norm_sq (n m : Direction) (z : Spinor) :
    ‖pauliProject n z - pauliProject m z‖ ^ 2 = (1 / 4 : ℝ) * ‖n - m‖ ^ 2 * ‖z‖ ^ 2 := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply,
    pauliProject_zero, pauliProject_one, hhalf, Real.norm_eq_abs, sq_abs,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem pauliProject_sub_norm (n m : Direction) (z : Spinor) :
    ‖pauliProject n z - pauliProject m z‖ = (1 / 2 : ℝ) * ‖n - m‖ * ‖z‖ := by
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖n - m‖ * ‖z‖ := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) hnn, pauliProject_sub_norm_sq]
  ring

lemma pauliProject_norm_le {n : Direction} (hn : ‖n‖ = 1) (v : Spinor) :
    ‖pauliProject n v‖ ≤ ‖v‖ := by
  have hsq : ‖pauliProject n v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [pauli_contract n hn v, sq_nonneg ‖v - pauliProject n v‖]
  nlinarith [norm_nonneg (pauliProject n v), norm_nonneg v]

lemma pauliProject_self_adjoint (n : Direction) (u v : Spinor) :
    ⟪u, pauliProject n v⟫_ℂ = ⟪pauliProject n u, v⟫_ℂ := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.ext_iff]
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    pauliProject_zero, pauliProject_one, hhalf]
  constructor <;> ring

lemma pauliProject_inner_self {n : Direction} (hn : ‖n‖ = 1) (v : Spinor) :
    ⟪v, pauliProject n v⟫_ℂ = ((‖pauliProject n v‖ ^ 2 : ℝ) : ℂ) := by
  calc
    ⟪v, pauliProject n v⟫_ℂ
      = ⟪v, pauliProject n (pauliProject n v)⟫_ℂ := by rw [pauliProject_idem hn]
    _ = ⟪pauliProject n v, pauliProject n v⟫_ℂ := pauliProject_self_adjoint n v (pauliProject n v)
    _ = ((‖pauliProject n v‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl

/-- Any unit spinor fixed by `pauliProject n` (for `‖n‖ = 1`) has Bloch vector `n`. -/
theorem bloch_eq_of_pauliProject_eq_self {n : Direction} {χ : Spinor}
    (_hn : ‖n‖ = 1) (hχ : ‖χ‖ = 1) (hfix : pauliProject n χ = χ) :
    bloch χ = n := by
  have hbloch_fix : pauliProject (bloch χ) χ = χ := by
    rw [bloch_project χ hχ χ, inner_self_eq_norm_sq_to_K, hχ]
    simp
  have hdiff : pauliProject n χ - pauliProject (bloch χ) χ = 0 := by
    rw [hfix, hbloch_fix, sub_self]
  have hsq := pauliProject_sub_norm_sq n (bloch χ) χ
  rw [hdiff, norm_zero, hχ] at hsq
  have hnorm_zero : ‖n - bloch χ‖ = 0 := by
    have h0 : ‖n - bloch χ‖ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp h0
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm

/-- Any unit spinor fixed by `pauliProject n` (for `‖n‖ = 1`) spans the range of `pauliProject n`. -/
theorem pauliProject_eq_inner_smul {n : Direction} {χ : Spinor}
    (hn : ‖n‖ = 1) (hχ : ‖χ‖ = 1) (hfix : pauliProject n χ = χ) (v : Spinor) :
    pauliProject n v = ⟪χ, v⟫_ℂ • χ := by
  rw [← bloch_eq_of_pauliProject_eq_self hn hχ hfix]
  exact bloch_project χ hχ v

/-- Exact norm-squared formula for projecting a unit spinor `χ₀` onto a unit direction `n`. -/
theorem pauliProject_norm_sq_of_unit {n : Direction} {χ₀ : Spinor}
    (hn : ‖n‖ = 1) (hχ₀ : ‖χ₀‖ = 1) :
    ‖pauliProject n χ₀‖ ^ 2 = 1 - (1 / 4 : ℝ) * ‖n - bloch χ₀‖ ^ 2 := by
  have hfix₀ : pauliProject (bloch χ₀) χ₀ = χ₀ := by
    rw [bloch_project χ₀ hχ₀ χ₀, inner_self_eq_norm_sq_to_K, hχ₀]
    simp
  have hsub : χ₀ - pauliProject n χ₀ = pauliProject (bloch χ₀) χ₀ - pauliProject n χ₀ := by
    rw [hfix₀]
  have hcomp : ‖χ₀ - pauliProject n χ₀‖ ^ 2 = (1 / 4 : ℝ) * ‖n - bloch χ₀‖ ^ 2 := by
    rw [hsub, pauliProject_sub_norm_sq, norm_sub_rev, hχ₀, one_pow, mul_one]
  have hcontract := pauli_contract n hn χ₀
  rw [hχ₀, one_pow, hcomp] at hcontract
  linarith

end PauliAlgebra

section SpinorNormalization

/-- Normalize a spinor to unit length (returns `0` at `0`). -/
def normalizeSpinor (w : Spinor) : Spinor :=
  (‖w‖⁻¹ : ℝ) • w

@[simp]
lemma normalizeSpinor_zero : normalizeSpinor 0 = 0 := by
  simp [normalizeSpinor]

lemma norm_normalizeSpinor {w : Spinor} (hw : w ≠ 0) :
    ‖normalizeSpinor w‖ = 1 := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [normalizeSpinor, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw),
    inv_mul_cancel₀ hnw.ne']

lemma normalizeSpinor_of_norm_eq_one {w : Spinor} (hw : ‖w‖ = 1) :
    normalizeSpinor w = w := by
  simp [normalizeSpinor, hw]

lemma smul_normalizeSpinor (w : Spinor) :
    ‖w‖ • normalizeSpinor w = w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [normalizeSpinor, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]

lemma pauliProject_normalizeSpinor (n : Direction) (w : Spinor) :
    pauliProject n (normalizeSpinor w) = (‖w‖⁻¹ : ℝ) • pauliProject n w :=
  pauliProject_real_smul n (‖w‖⁻¹) w

lemma spinor_norm_sub_sq (u w : Spinor) :
    ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪u, w⟫_ℂ).re + ‖w‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    RCLike.inner_apply, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact Hilbert-space decomposition of `‖u - w‖²` into radial and angular parts. -/
theorem norm_sub_sq_normalizeSpinor {u w : Spinor} (hu : u ≠ 0) (hw : w ≠ 0) :
    ‖u - w‖ ^ 2 =
      (‖u‖ - ‖w‖) ^ 2 + ‖u‖ * ‖w‖ * ‖normalizeSpinor u - normalizeSpinor w‖ ^ 2 := by
  set u' := normalizeSpinor u
  set w' := normalizeSpinor w
  have hu' : ‖u'‖ = 1 := norm_normalizeSpinor hu
  have hw' : ‖w'‖ = 1 := norm_normalizeSpinor hw
  have hinner : (⟪u, w⟫_ℂ).re = ‖u‖ * ‖w‖ * (⟪u', w'⟫_ℂ).re := by
    conv_lhs => rw [← smul_normalizeSpinor u, ← smul_normalizeSpinor w]
    change (⟪(‖u‖ : ℝ) • u', (‖w‖ : ℝ) • w'⟫_ℂ).re = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_left, inner_smul_right]
    simp [Complex.mul_re]
    ring
  rw [spinor_norm_sub_sq u w, spinor_norm_sub_sq u' w', hu', hw', hinner]
  ring

theorem mul_norm_sub_sq_normalizeSpinor_le {u w : Spinor} (hu : u ≠ 0) (hw : w ≠ 0) :
    ‖u‖ * ‖w‖ * ‖normalizeSpinor u - normalizeSpinor w‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
  rw [norm_sub_sq_normalizeSpinor hu hw]
  linarith [sq_nonneg (‖u‖ - ‖w‖)]

/-- Standard spin-up basis spinor `(1, 0)`. -/
def spinUp : Spinor := WithLp.toLp 2 ![1, 0]

/-- Standard spin-down basis spinor `(0, 1)`. -/
def spinDown : Spinor := WithLp.toLp 2 ![0, 1]

lemma norm_spinUp : ‖spinUp‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [spinUp]

lemma norm_spinDown : ‖spinDown‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [spinDown]

lemma bloch_spinUp : bloch spinUp = WithLp.toLp 2 ![0, 0, 1] := by
  refine PiLp.ext (fun i => ?_)
  fin_cases i <;> simp [bloch, spinUp]

lemma bloch_spinDown : bloch spinDown = WithLp.toLp 2 ![0, 0, -1] := by
  refine PiLp.ext (fun i => ?_)
  fin_cases i <;> simp [bloch, spinDown]

/-- Canonical unit spinor with Pauli direction `n₀` for any unit vector `n₀ : Direction`. -/
def baseSpinor (n₀ : Direction) : Spinor :=
  if 0 ≤ n₀ 2 then
    normalizeSpinor (pauliProject n₀ spinUp)
  else
    normalizeSpinor (pauliProject n₀ spinDown)

private lemma pauliProject_spinUp_ne_zero {n₀ : Direction} (hn₀ : ‖n₀‖ = 1) (hz : 0 ≤ n₀ 2) :
    pauliProject n₀ spinUp ≠ 0 := by
  have hn_sq : (n₀ 0) ^ 2 + (n₀ 1) ^ 2 + (n₀ 2) ^ 2 = 1 := by
    have h : ‖n₀‖ ^ 2 = 1 := by rw [hn₀, one_pow]
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using h
  have hdist : ‖n₀ - bloch spinUp‖ ^ 2 = 2 - 2 * n₀ 2 := by
    rw [bloch_spinUp, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hnorm : ‖pauliProject n₀ spinUp‖ ^ 2 = (1 + n₀ 2) / 2 := by
    rw [pauliProject_norm_sq_of_unit hn₀ norm_spinUp, hdist]
    ring
  intro hzero
  rw [hzero, norm_zero] at hnorm
  linarith

private lemma pauliProject_spinDown_ne_zero {n₀ : Direction} (hn₀ : ‖n₀‖ = 1) (hz : ¬ 0 ≤ n₀ 2) :
    pauliProject n₀ spinDown ≠ 0 := by
  have hn_sq : (n₀ 0) ^ 2 + (n₀ 1) ^ 2 + (n₀ 2) ^ 2 = 1 := by
    have h : ‖n₀‖ ^ 2 = 1 := by rw [hn₀, one_pow]
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using h
  have hdist : ‖n₀ - bloch spinDown‖ ^ 2 = 2 + 2 * n₀ 2 := by
    rw [bloch_spinDown, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hnorm : ‖pauliProject n₀ spinDown‖ ^ 2 = (1 - n₀ 2) / 2 := by
    rw [pauliProject_norm_sq_of_unit hn₀ norm_spinDown, hdist]
    ring
  intro hzero
  rw [hzero, norm_zero] at hnorm
  linarith

theorem baseSpinor_norm {n₀ : Direction} (hn₀ : ‖n₀‖ = 1) :
    ‖baseSpinor n₀‖ = 1 := by
  unfold baseSpinor
  split_ifs with hz
  · exact norm_normalizeSpinor (pauliProject_spinUp_ne_zero hn₀ hz)
  · exact norm_normalizeSpinor (pauliProject_spinDown_ne_zero hn₀ hz)

theorem baseSpinor_fix {n₀ : Direction} (hn₀ : ‖n₀‖ = 1) :
    pauliProject n₀ (baseSpinor n₀) = baseSpinor n₀ := by
  unfold baseSpinor
  split_ifs with hz
  · rw [pauliProject_normalizeSpinor, pauliProject_idem hn₀]; rfl
  · rw [pauliProject_normalizeSpinor, pauliProject_idem hn₀]; rfl

theorem baseSpinor_bloch {n₀ : Direction} (hn₀ : ‖n₀‖ = 1) :
    bloch (baseSpinor n₀) = n₀ :=
  bloch_eq_of_pauliProject_eq_self hn₀ (baseSpinor_norm hn₀) (baseSpinor_fix hn₀)

theorem baseSpinor_pauliProject {n₀ : Direction} (hn₀ : ‖n₀‖ = 1) (v : Spinor) :
    pauliProject n₀ v = ⟪baseSpinor n₀, v⟫_ℂ • baseSpinor n₀ :=
  pauliProject_eq_inner_smul hn₀ (baseSpinor_norm hn₀) (baseSpinor_fix hn₀) v

end SpinorNormalization

section SinglePatch

/-- Sharp absolute Lipschitz factor `1 / √3` relating `‖χ x - χ y‖` to `‖n x - n y‖`
on a patch of oscillation at most `1`. -/
def frameLipConst : ℝ := 1 / Real.sqrt 3

lemma frameLipConst_pos : 0 < frameLipConst := by
  unfold frameLipConst
  positivity

lemma frameLipConst_nonneg : 0 ≤ frameLipConst :=
  frameLipConst_pos.le

lemma frameLipConst_sq : frameLipConst ^ 2 = 1 / 3 := by
  unfold frameLipConst
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma frameLipConst_le_one : frameLipConst ≤ 1 := by
  have hsq : frameLipConst ^ 2 ≤ 1 ^ 2 := by
    rw [frameLipConst_sq]
    norm_num
  nlinarith [frameLipConst_nonneg]

/-- `NNReal` version of `frameLipConst = 1 / √3` for `LipschitzOnWith` and `LipschitzWith`. -/
def frameLipNNReal : ℝ≥0 := ⟨frameLipConst, frameLipConst_nonneg⟩

@[simp]
lemma coe_frameLipNNReal : (frameLipNNReal : ℝ) = frameLipConst := rfl

lemma frameLipNNReal_le_one : frameLipNNReal ≤ 1 := by
  exact_mod_cast frameLipConst_le_one

/-- Spinor field obtained by projecting a fixed base spinor `χ₀` onto `pauliProject (n x)`
and normalizing at each point `x : Space d`. -/
def spinFrameFrom {d : Dim} (χ₀ : Spinor) (n : Space d → Direction) (x : Space d) : Spinor :=
  normalizeSpinor (pauliProject (n x) χ₀)

lemma three_quarters_le_proj_norm_sq {n : Direction} {χ₀ : Spinor}
    (hn : ‖n‖ = 1) (hχ₀ : ‖χ₀‖ = 1) (hosc : ‖n - bloch χ₀‖ ≤ 1) :
    (3 / 4 : ℝ) ≤ ‖pauliProject n χ₀‖ ^ 2 := by
  rw [pauliProject_norm_sq_of_unit hn hχ₀]
  have hsq : ‖n - bloch χ₀‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (n - bloch χ₀)]
  linarith

lemma half_le_proj_norm {n : Direction} {χ₀ : Spinor}
    (hn : ‖n‖ = 1) (hχ₀ : ‖χ₀‖ = 1) (hosc : ‖n - bloch χ₀‖ ≤ 1) :
    (1 / 2 : ℝ) ≤ ‖pauliProject n χ₀‖ := by
  have hsq := three_quarters_le_proj_norm_sq hn hχ₀ hosc
  nlinarith [norm_nonneg (pauliProject n χ₀)]

lemma proj_ne_zero_of_osc_le_one {n : Direction} {χ₀ : Spinor}
    (hn : ‖n‖ = 1) (hχ₀ : ‖χ₀‖ = 1) (hosc : ‖n - bloch χ₀‖ ≤ 1) :
    pauliProject n χ₀ ≠ 0 := by
  have h := half_le_proj_norm hn hχ₀ hosc
  intro h0
  rw [h0, norm_zero] at h
  linarith

theorem spinFrameFrom_norm {d : Dim} {χ₀ : Spinor} {n : Space d → Direction} {x : Space d}
    (hχ₀ : ‖χ₀‖ = 1) (hn : ‖n x‖ = 1) (hosc : ‖n x - bloch χ₀‖ ≤ 1) :
    ‖spinFrameFrom χ₀ n x‖ = 1 :=
  norm_normalizeSpinor (proj_ne_zero_of_osc_le_one hn hχ₀ hosc)

theorem spinFrameFrom_fix {d : Dim} {χ₀ : Spinor} {n : Space d → Direction} {x : Space d}
    (hn : ‖n x‖ = 1) :
    pauliProject (n x) (spinFrameFrom χ₀ n x) = spinFrameFrom χ₀ n x := by
  unfold spinFrameFrom
  rw [pauliProject_normalizeSpinor, pauliProject_idem hn]
  rfl

theorem spinFrameFrom_bloch {d : Dim} {χ₀ : Spinor} {n : Space d → Direction} {x : Space d}
    (hχ₀ : ‖χ₀‖ = 1) (hn : ‖n x‖ = 1) (hosc : ‖n x - bloch χ₀‖ ≤ 1) :
    bloch (spinFrameFrom χ₀ n x) = n x :=
  bloch_eq_of_pauliProject_eq_self hn (spinFrameFrom_norm hχ₀ hn hosc) (spinFrameFrom_fix hn)

theorem spinFrameFrom_pauliProject {d : Dim} {χ₀ : Spinor} {n : Space d → Direction} {x : Space d}
    (hχ₀ : ‖χ₀‖ = 1) (hn : ‖n x‖ = 1) (hosc : ‖n x - bloch χ₀‖ ≤ 1) (v : Spinor) :
    pauliProject (n x) v = ⟪spinFrameFrom χ₀ n x, v⟫_ℂ • spinFrameFrom χ₀ n x :=
  pauliProject_eq_inner_smul hn (spinFrameFrom_norm hχ₀ hn hosc) (spinFrameFrom_fix hn) v

theorem spinFrameFrom_sub_sq_le {d : Dim} {χ₀ : Spinor} {n : Space d → Direction} {x y : Space d}
    (hχ₀ : ‖χ₀‖ = 1) (hnx : ‖n x‖ = 1) (hny : ‖n y‖ = 1)
    (hoscx : ‖n x - bloch χ₀‖ ≤ 1) (hoscy : ‖n y - bloch χ₀‖ ≤ 1) :
    ‖spinFrameFrom χ₀ n x - spinFrameFrom χ₀ n y‖ ^ 2 ≤ (1 / 3 : ℝ) * ‖n x - n y‖ ^ 2 := by
  set u := pauliProject (n x) χ₀
  set w := pauliProject (n y) χ₀
  have hu_ne : u ≠ 0 := proj_ne_zero_of_osc_le_one hnx hχ₀ hoscx
  have hw_ne : w ≠ 0 := proj_ne_zero_of_osc_le_one hny hχ₀ hoscy
  have hu_sq : (3 / 4 : ℝ) ≤ ‖u‖ ^ 2 := three_quarters_le_proj_norm_sq hnx hχ₀ hoscx
  have hw_sq : (3 / 4 : ℝ) ≤ ‖w‖ ^ 2 := three_quarters_le_proj_norm_sq hny hχ₀ hoscy
  have hprod_sq : (3 / 4 : ℝ) ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
    rw [mul_pow]
    nlinarith
  have hprod : (3 / 4 : ℝ) ≤ ‖u‖ * ‖w‖ := by
    have hnn : 0 ≤ ‖u‖ * ‖w‖ := mul_nonneg (norm_nonneg u) (norm_nonneg w)
    nlinarith
  have hmul := mul_norm_sub_sq_normalizeSpinor_le hu_ne hw_ne
  have hdiff : ‖u - w‖ ^ 2 = (1 / 4 : ℝ) * ‖n x - n y‖ ^ 2 := by
    rw [pauliProject_sub_norm_sq, hχ₀, one_pow, mul_one]
  have hlower :
      (3 / 4 : ℝ) * ‖spinFrameFrom χ₀ n x - spinFrameFrom χ₀ n y‖ ^ 2 ≤
        ‖u‖ * ‖w‖ * ‖spinFrameFrom χ₀ n x - spinFrameFrom χ₀ n y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  change ‖u‖ * ‖w‖ * ‖spinFrameFrom χ₀ n x - spinFrameFrom χ₀ n y‖ ^ 2 ≤ ‖u - w‖ ^ 2 at hmul
  linarith

theorem spinFrameFrom_sub_le {d : Dim} {χ₀ : Spinor} {n : Space d → Direction} {x y : Space d}
    (hχ₀ : ‖χ₀‖ = 1) (hnx : ‖n x‖ = 1) (hny : ‖n y‖ = 1)
    (hoscx : ‖n x - bloch χ₀‖ ≤ 1) (hoscy : ‖n y - bloch χ₀‖ ≤ 1) :
    ‖spinFrameFrom χ₀ n x - spinFrameFrom χ₀ n y‖ ≤ frameLipConst * ‖n x - n y‖ := by
  have hsq : ‖spinFrameFrom χ₀ n x - spinFrameFrom χ₀ n y‖ ^ 2 ≤
      (frameLipConst * ‖n x - n y‖) ^ 2 := by
    rw [mul_pow, frameLipConst_sq]
    exact spinFrameFrom_sub_sq_le hχ₀ hnx hny hoscx hoscy
  have hrhs : 0 ≤ frameLipConst * ‖n x - n y‖ :=
    mul_nonneg frameLipConst_nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (spinFrameFrom χ₀ n x - spinFrameFrom χ₀ n y)]

lemma spinFrameFrom_eq_of_eq {d : Dim} (χ₀ : Spinor) (n : Space d → Direction)
    {x y : Space d} (h : n x = n y) :
    spinFrameFrom χ₀ n x = spinFrameFrom χ₀ n y := by
  simp only [spinFrameFrom, h]

open Classical in
/-- Base spinor associated to a patch `D ⊆ Space d` and direction field `n`:
`baseSpinor (n x₀)` for a chosen `x₀ ∈ D` when `D` is nonempty, and `spinUp` when `D = ∅`. -/
def patchBaseSpinor {d : Dim} (D : Set (Space d)) (n : Space d → Direction) : Spinor :=
  if hD : D.Nonempty then baseSpinor (n hD.some) else spinUp

/-- Phase-aligned normalized spinor field `χ : Space d → Spinor` on a patch `D`, obtained by
projecting `patchBaseSpinor D n` onto `pauliProject (n x)` and normalizing. -/
def patchSpinor {d : Dim} (D : Set (Space d)) (n : Space d → Direction) : Space d → Spinor :=
  spinFrameFrom (patchBaseSpinor D n) n

lemma patchBaseSpinor_norm {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    (hn : ∀ x ∈ D, ‖n x‖ = 1) :
    ‖patchBaseSpinor D n‖ = 1 := by
  classical
  unfold patchBaseSpinor
  split_ifs with hD
  · exact baseSpinor_norm (hn hD.some hD.some_mem)
  · exact norm_spinUp

lemma patchBaseSpinor_osc_le_one {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    {x : Space d} (hx : x ∈ D) :
    ‖n x - bloch (patchBaseSpinor D n)‖ ≤ 1 := by
  classical
  have hD : D.Nonempty := ⟨x, hx⟩
  have hbase : patchBaseSpinor D n = baseSpinor (n hD.some) := by
    simp only [patchBaseSpinor, hD, ↓reduceDIte]
  rw [hbase, baseSpinor_bloch (hn hD.some hD.some_mem)]
  exact hosc x hx hD.some hD.some_mem

/-- Before normalization, the projected base spinor on `D` has squared norm at least `3/4`
(and norm at least `1/2`, matching Lemma 3.1 of the paper). -/
theorem three_quarters_le_patchProj_norm_sq {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} (hn : ∀ x ∈ D, ‖n x‖ = 1)
    (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1) {x : Space d} (hx : x ∈ D) :
    (3 / 4 : ℝ) ≤ ‖pauliProject (n x) (patchBaseSpinor D n)‖ ^ 2 :=
  three_quarters_le_proj_norm_sq (hn x hx) (patchBaseSpinor_norm hn)
    (patchBaseSpinor_osc_le_one hn hosc hx)

theorem half_le_patchProj_norm {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} (hn : ∀ x ∈ D, ‖n x‖ = 1)
    (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1) {x : Space d} (hx : x ∈ D) :
    (1 / 2 : ℝ) ≤ ‖pauliProject (n x) (patchBaseSpinor D n)‖ :=
  half_le_proj_norm (hn x hx) (patchBaseSpinor_norm hn)
    (patchBaseSpinor_osc_le_one hn hosc hx)

theorem patchSpinor_norm {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    {x : Space d} (hx : x ∈ D) :
    ‖patchSpinor D n x‖ = 1 :=
  spinFrameFrom_norm (patchBaseSpinor_norm hn) (hn x hx)
    (patchBaseSpinor_osc_le_one hn hosc hx)

theorem patchSpinor_fix {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    (hn : ∀ x ∈ D, ‖n x‖ = 1) {x : Space d} (hx : x ∈ D) :
    pauliProject (n x) (patchSpinor D n x) = patchSpinor D n x :=
  spinFrameFrom_fix (hn x hx)

theorem patchSpinor_bloch {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    {x : Space d} (hx : x ∈ D) :
    bloch (patchSpinor D n x) = n x :=
  spinFrameFrom_bloch (patchBaseSpinor_norm hn) (hn x hx)
    (patchBaseSpinor_osc_le_one hn hosc hx)

theorem patchSpinor_pauliProject {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    {x : Space d} (hx : x ∈ D) (v : Spinor) :
    pauliProject (n x) v = ⟪patchSpinor D n x, v⟫_ℂ • patchSpinor D n x :=
  spinFrameFrom_pauliProject (patchBaseSpinor_norm hn) (hn x hx)
    (patchBaseSpinor_osc_le_one hn hosc hx) v

theorem patchSpinor_sub_sq_le {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    {x y : Space d} (hx : x ∈ D) (hy : y ∈ D) :
    ‖patchSpinor D n x - patchSpinor D n y‖ ^ 2 ≤ (1 / 3 : ℝ) * ‖n x - n y‖ ^ 2 :=
  spinFrameFrom_sub_sq_le (patchBaseSpinor_norm hn) (hn x hx) (hn y hy)
    (patchBaseSpinor_osc_le_one hn hosc hx) (patchBaseSpinor_osc_le_one hn hosc hy)

theorem patchSpinor_sub_le {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    {x y : Space d} (hx : x ∈ D) (hy : y ∈ D) :
    ‖patchSpinor D n x - patchSpinor D n y‖ ≤ frameLipConst * ‖n x - n y‖ :=
  spinFrameFrom_sub_le (patchBaseSpinor_norm hn) (hn x hx) (hn y hy)
    (patchBaseSpinor_osc_le_one hn hosc hx) (patchBaseSpinor_osc_le_one hn hosc hy)

theorem patchSpinor_sub_le_norm {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    {x y : Space d} (hx : x ∈ D) (hy : y ∈ D) :
    ‖patchSpinor D n x - patchSpinor D n y‖ ≤ ‖n x - n y‖ :=
  (patchSpinor_sub_le hn hosc hx hy).trans
    (mul_le_of_le_one_left (norm_nonneg _) frameLipConst_le_one)

/-- If `n` is `K`-Lipschitz on `D`, then `patchSpinor D n` is `(frameLipNNReal * K)`-Lipschitz
on `D` (with `frameLipNNReal = 1 / √3 ≤ 1`). -/
theorem patchSpinor_lipschitzOnWith {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    {K : ℝ≥0} (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    (hlip : LipschitzOnWith K n D) :
    LipschitzOnWith (frameLipNNReal * K) (patchSpinor D n) D := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
  intro x hx y hy
  simp only [dist_eq_norm, NNReal.coe_mul, coe_frameLipNNReal]
  calc
    ‖patchSpinor D n x - patchSpinor D n y‖
      ≤ frameLipConst * ‖n x - n y‖ := patchSpinor_sub_le hn hosc hx hy
    _ ≤ frameLipConst * ((K : ℝ) * ‖x - y‖) := by
        refine mul_le_mul_of_nonneg_left ?_ frameLipConst_nonneg
        simpa only [dist_eq_norm] using hlip x hx y hy
    _ = frameLipConst * (K : ℝ) * ‖x - y‖ := by ring

theorem patchSpinor_lipschitzOnWith_same {d : Dim} {D : Set (Space d)} {n : Space d → Direction}
    {K : ℝ≥0} (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1)
    (hlip : LipschitzOnWith K n D) :
    LipschitzOnWith K (patchSpinor D n) D :=
  (patchSpinor_lipschitzOnWith hn hosc hlip).weaken
    (mul_le_of_le_one_left (zero_le : (0 : ℝ≥0) ≤ K) frameLipNNReal_le_one)

theorem patchSpinor_lipschitzWith {d : Dim} {n : Space d → Direction}
    {K : ℝ≥0} (hn : ∀ x, ‖n x‖ = 1) (hosc : ∀ x y, ‖n x - n y‖ ≤ 1)
    (hlip : LipschitzWith K n) :
    LipschitzWith (frameLipNNReal * K) (patchSpinor Set.univ n) := by
  rw [← lipschitzOnWith_univ] at hlip ⊢
  exact patchSpinor_lipschitzOnWith (fun x _ => hn x) (fun x _ y _ => hosc x y) hlip

theorem patchSpinor_eq_of_eq {d : Dim} (D : Set (Space d)) (n : Space d → Direction)
    {x y : Space d} (h : n x = n y) :
    patchSpinor D n x = patchSpinor D n y :=
  spinFrameFrom_eq_of_eq (patchBaseSpinor D n) n h

/-- If `n` is constant on `D`, then `patchSpinor D n` is constant on `D`. -/
theorem patchSpinor_constOn {d : Dim} (D : Set (Space d)) (n : Space d → Direction)
    (hconst : ∀ x ∈ D, ∀ y ∈ D, n x = n y) :
    ∀ x ∈ D, ∀ y ∈ D, patchSpinor D n x = patchSpinor D n y :=
  fun x hx y hy => patchSpinor_eq_of_eq D n (hconst x hx y hy)

theorem patchSpinor_eq_baseSpinor_of_const {d : Dim} {D : Set (Space d)}
    {n : Space d → Direction} {n₀ : Direction} (hn₀ : ‖n₀‖ = 1)
    (hconst : ∀ y ∈ D, n y = n₀) {x : Space d} (hx : x ∈ D) :
    patchSpinor D n x = baseSpinor n₀ := by
  classical
  have hD : D.Nonempty := ⟨x, hx⟩
  have hbase : patchBaseSpinor D n = baseSpinor (n hD.some) := by
    simp only [patchBaseSpinor, hD, ↓reduceDIte]
  unfold patchSpinor spinFrameFrom
  rw [hbase, hconst hD.some hD.some_mem, hconst x hx,
    baseSpinor_fix hn₀, normalizeSpinor_of_norm_eq_one (baseSpinor_norm hn₀)]

/-- If `n` is globally constant, then `patchSpinor D n` is globally constant. -/
theorem patchSpinor_const {d : Dim} (D : Set (Space d)) {n : Space d → Direction}
    {n₀ : Direction} (hconst : ∀ x, n x = n₀) :
    ∃ χ₀ : Spinor, ∀ x, patchSpinor D n x = χ₀ :=
  ⟨normalizeSpinor (pauliProject n₀ (patchBaseSpinor D n)), fun x => by
    simp [patchSpinor, spinFrameFrom, hconst x]⟩

/-- Packaged single-patch specification of Lemma 3.1 with explicit sharp constant
`C = frameLipConst = 1 / √3`. -/
theorem exists_patch_spinor {d : Dim} (D : Set (Space d)) (n : Space d → Direction)
    (hn : ∀ x ∈ D, ‖n x‖ = 1) (hosc : ∀ x ∈ D, ∀ y ∈ D, ‖n x - n y‖ ≤ 1) :
    ∃ χ : Space d → Spinor,
      (∀ x ∈ D, ‖χ x‖ = 1) ∧
      (∀ x ∈ D, ∀ v : Spinor, pauliProject (n x) v = ⟪χ x, v⟫_ℂ • χ x) ∧
      (∀ x ∈ D, ∀ y ∈ D, ‖χ x - χ y‖ ≤ frameLipConst * ‖n x - n y‖) ∧
      (∀ K : ℝ≥0, LipschitzOnWith K n D → LipschitzOnWith (frameLipNNReal * K) χ D) ∧
      ((∀ x ∈ D, ∀ y ∈ D, n x = n y) → ∀ x ∈ D, ∀ y ∈ D, χ x = χ y) :=
  ⟨patchSpinor D n,
    fun _ hx => patchSpinor_norm hn hosc hx,
    fun _ hx v => patchSpinor_pauliProject hn hosc hx v,
    fun _ hx _ hy => patchSpinor_sub_le hn hosc hx hy,
    fun _ hlip => patchSpinor_lipschitzOnWith hn hosc hlip,
    patchSpinor_constOn D n⟩

end SinglePatch

end RoundDrop.SpinFrame
