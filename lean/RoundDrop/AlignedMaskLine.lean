-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceMask
public import RoundDrop.SpinFramePatch

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

namespace AlignedMask
open SpinFrame

/-- Saturating the direction keeps the Pauli operator Lipschitz through
the origin and agrees with radial normalization above half intensity. -/
def scale (p : Direction) : ℝ := max (1/2) ‖p‖
def sat (p : Direction) : Direction := (scale p)⁻¹ • p
def proj (p : Direction) : Line := line (sat p)

lemma scale_pos (p : Direction) : 0 < scale p :=
  lt_max_of_lt_left (by norm_num)

lemma scale_sat (p : Direction) : scale p • sat p = p :=
  smul_inv_smul₀ (scale_pos p).ne' _

lemma sat_le (p : Direction) : ‖sat p‖ ≤ 1 := by
  rw [sat,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (scale_pos p)),
    inv_mul_le_iff₀ (scale_pos p),mul_one]
  exact le_max_right _ _

lemma sat_unit {p : Direction} (h : ‖p‖ = 1) : sat p = p := by
  rw [sat,scale,h,max_eq_right (by norm_num : (1:ℝ)/2 ≤ 1),inv_one,one_smul]

lemma sat_direction {p : Direction} (hp : 1/2 < ‖p‖) :
    sat p = direction p ∧ ‖direction p‖ = 1 := by
  have h0 : 0 < ‖p‖ := by linarith
  refine ⟨by rw [sat,scale,max_eq_right hp.le,direction],?_⟩
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h0),inv_mul_cancel₀ h0.ne']

lemma sat_sub (p q : Direction) : ‖sat p - sat q‖ ≤ 4 * ‖p-q‖ := by
  have hscale : |scale q - scale p| ≤ ‖p-q‖ := by
    have h := abs_norm_sub_norm_le p q
    unfold scale
    rw [abs_le] at h ⊢
    have := norm_nonneg (p-q)
    rw [max_def,max_def]
    split_ifs <;> constructor <;> linarith
  have he : scale p • (sat p - sat q) = p - q + (scale q - scale p) • sat q := by
    rw [smul_sub,sub_smul,scale_sat,scale_sat]
    abel
  have h1 : scale p * ‖sat p - sat q‖ ≤ ‖p-q‖ + ‖p-q‖ := by
    rw [← abs_of_pos (scale_pos p),← Real.norm_eq_abs,← norm_smul,he]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sat_le _)).trans hscale
  linarith only [h1,mul_le_mul_of_nonneg_right
    (show 1/2 ≤ scale p from le_max_left _ _) (norm_nonneg (sat p - sat q))]

lemma half_id (v : Spinor) : pauliProject 0 v = (1/2 : ℝ) • v := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_,?_⟩) <;>
    simp [Pieces.pauliProject_zero,Pieces.pauliProject_one,PiLp.smul_apply]

lemma proj_le (p : Direction) (v : Spinor) : ‖proj p v‖ ≤ ‖v‖ := by
  change ‖pauliProject (sat p) v‖ ≤ ‖v‖
  have he := norm_le_norm_sub_add (pauliProject (sat p) v) (pauliProject 0 v)
  rw [pauliProject_sub_norm,sub_zero,half_id,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)] at he
  linarith only [he,mul_le_of_le_one_left (norm_nonneg v) (sat_le p)]

lemma proj_sub (p q : Direction) (v : Spinor) :
    ‖proj p v - proj q v‖ ≤ 2*‖p-q‖*‖v‖ := by
  change ‖pauliProject (sat p) v - pauliProject (sat q) v‖ ≤ _
  rw [pauliProject_sub_norm]
  exact mul_le_mul_of_nonneg_right (by linarith only [sat_sub p q]) (norm_nonneg _)

lemma proj_aligned {p : Direction} (hp : 1/2 < ‖p‖) (z : Spinor) :
    line (direction p) (proj p z) = proj p z := by
  rw [proj,(sat_direction hp).1]
  exact pauliProject_idem (sat_direction hp).2 z

/-- The interpolation parameter is one on the unmodified interior. -/
def blend (a : ℝ) (p : Direction) : Line :=
  a • ContinuousLinearMap.id ℂ Spinor + (1-a) • proj p

lemma blend_apply (a : ℝ) (p : Direction) (v : Spinor) :
    blend a p v = a • v + (1-a) • proj p v := rfl

lemma blend_one (p : Direction) : blend 1 p = ContinuousLinearMap.id ℂ Spinor := by
  apply ContinuousLinearMap.ext
  intro v
  rw [blend_apply,sub_self,zero_smul,one_smul,add_zero]
  rfl

lemma blend_zero (p : Direction) : blend 0 p = proj p := by
  apply ContinuousLinearMap.ext
  intro v
  rw [blend_apply,sub_zero,zero_smul,one_smul,zero_add]

lemma blend_le {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (p : Direction) :
    ‖blend a p‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [blend_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha.1,
    abs_of_nonneg (sub_nonneg.mpr ha.2)]
  linarith only [mul_le_mul_of_nonneg_left (proj_le p v) (sub_nonneg.mpr ha.2)]

/-- The cost of changing the interpolation parameter contains the mismatch
of the projected vector. This factor is needed before taking derivatives. -/
lemma blend_gap {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (b : ℝ)
    (p q : Direction) (v : Spinor) :
    ‖blend a p v - blend b q v‖ ≤
      2*‖p-q‖*‖v‖ + |a-b| * ‖v - proj q v‖ := by
  have he : blend a p v - blend b q v =
      (1-a) • (proj p v - proj q v) + (a-b) • (v - proj q v) := by
    simp only [blend_apply,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ha.2)]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha.1)).trans
    (proj_sub _ _ _)) le_rfl

end AlignedMask
end RoundDrop.Splice
