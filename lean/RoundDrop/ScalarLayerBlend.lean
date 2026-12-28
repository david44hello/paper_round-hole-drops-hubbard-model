-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ScalarLayerGates

@[expose] public section
noncomputable section
namespace RoundDrop.Splice.ScalarLayer

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Classical

variable {d : Dim} {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d}
  {m : Space d → Direction} {w D : ℝ} {x : Space d}

def sat (t : ℝ) := min (max t 0) 1

lemma sat_range (t : ℝ) : sat t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

lemma sat_zero {t : ℝ} (h : t ≤ 0) : sat t = 0 := by
  rw [sat,max_eq_right h,min_eq_left zero_le_one]

lemma sat_one {t : ℝ} (h : 1 ≤ t) : sat t = 1 :=
  min_eq_right (h.trans (le_max_left _ _))

lemma sat_move (s t : ℝ) : ‖sat s - sat t‖ ≤ ‖s-t‖ := by
  have hl : LipschitzWith 1 sat := (LipschitzWith.id.max_const 0).min_const 1
  simpa using hl.norm_sub_le s t

def width (w : ℝ) := min 1 (w/3)

lemma width_lower (hw : 1 ≤ w) : 1/3 ≤ width w :=
  le_min (by norm_num) (by linarith)

lemma width_pos (hw : 1 ≤ w) : 0 < width w :=
  lt_of_lt_of_le (by norm_num) (width_lower hw)

def weight (Q : Window d) (w : ℝ) (x : Space d) := sat (1 + Q.depth x / width w)

def select (m : Space d → Direction) (x : Space d) := sat (4 * ‖m x‖ - 2)

def blend (Q : Window d) (e : Exterior) (w : ℝ) (m : Space d → Direction) (x : Space d) :=
  weight Q w x * select m x + (1 - weight Q w x) * Q.tail e x

lemma weight_range (Q : Window d) (w : ℝ) (x : Space d) :
    weight Q w x ∈ Set.Icc (0:ℝ) 1 := sat_range _

lemma select_range (m : Space d → Direction) (x : Space d) :
    select m x ∈ Set.Icc (0:ℝ) 1 := sat_range _

lemma tail_range (Q : Window d) (e : Exterior) (x : Space d) :
    Q.tail e x ∈ Set.Icc (0:ℝ) 1 := by
  cases e
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩

lemma blend_range (Q : Window d) (e : Exterior) (w : ℝ) (m : Space d → Direction)
    (x : Space d) : blend Q e w m x ∈ Set.Icc (0:ℝ) 1 := by
  have h := (weight_range Q w x).1
  have h' := sub_nonneg.mpr (weight_range Q w x).2
  have hs := select_range m x
  have ht := tail_range Q e x
  refine ⟨add_nonneg (mul_nonneg h hs.1) (mul_nonneg h' ht.1),?_⟩
  unfold blend
  linarith only [mul_le_of_le_one_right h hs.2,mul_le_of_le_one_right h' ht.2]

lemma blend_in (e : Exterior) (m : Space d → Direction) (hw : 1 ≤ w) (hx : 0 ≤ Q.depth x) :
    blend Q e w m x = select m x := by
  have h : weight Q w x = 1 :=
    sat_one (le_add_of_nonneg_right (div_nonneg hx (width_pos hw).le))
  simp [blend,h]

lemma blend_out (e : Exterior) (m : Space d → Direction) (hw : 1 ≤ w)
    (hx : Q.depth x ≤ -width w) : blend Q e w m x = Q.tail e x := by
  have h : weight Q w x = 0 := by
    apply sat_zero
    have : Q.depth x / width w ≤ -1 := (div_le_iff₀ (width_pos hw)).mpr (by linarith)
    linarith
  simp [blend,h]

lemma select_zero (h : ‖m x‖ ≤ 1/2) : select m x = 0 :=
  sat_zero (by linarith)

lemma select_one (h : 3/4 ≤ ‖m x‖) : select m x = 1 :=
  sat_one (by linarith)

lemma weight_move (Q : Window d) (hw : 1 ≤ w) : Moves (weight Q w) 3 := by
  intro y x
  refine (sat_move _ _).trans ?_
  rw [add_sub_add_left_eq_sub,← sub_div,norm_div,Real.norm_of_nonneg (width_pos hw).le]
  apply (div_le_iff₀ (width_pos hw)).mpr
  refine (depth_move Q y x).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (width_lower hw) (norm_nonneg (y-x))]

lemma select_move (m : Space d → Direction) (y x : Space d) :
    ‖select m y - select m x‖ ≤ 4 * ‖m y - m x‖ := by
  refine (sat_move _ _).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num)

lemma height_move (Q : Window d) : Moves Q.height 1 := by
  intro y x
  have hh := PiLp.norm_apply_le (Q.coord y - Q.coord x) (firstAxis d)
  rw [PiLp.sub_apply,Window.coord,Window.coord,← map_sub,LinearIsometryEquiv.norm_map,
    sub_sub_sub_cancel_right] at hh
  rw [one_mul]
  exact hh

lemma tail_move (Q : Window d) (e : Exterior) : Moves (Q.tail e) 1 := by
  intro y x
  cases e
  · simp [Window.tail]
  · simp [Window.tail]
  · have ht (z : Space d) : Q.tail .half z = sat (-Q.height z) := min_comm _ _
    rw [ht,ht]
    refine (sat_move _ _).trans ?_
    rw [neg_sub_neg,norm_sub_rev]
    exact height_move Q y x

/-- The constant term in the slope comes from the interpolation weight
and the wall. Only local variations of m enter the other term. -/
lemma blend_change (Q : Window d) (e : Exterior) (hw : 1 ≤ w) (m : Space d → Direction)
    (y x : Space d) :
    ‖blend Q e w m y - blend Q e w m x‖ ≤ 7 * ‖y-x‖ + 4 * ‖m y - m x‖ := by
  have h₁ := (mul_change (weight_range Q w y) (select_range m x)).trans
    (add_le_add (weight_move Q hw y x) (select_move m y x))
  have hc : 1 - weight Q w y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (weight_range Q w y).2,sub_le_self _ (weight_range Q w y).1⟩
  have h₂ := mul_change (c := 1 - weight Q w x) (b := Q.tail e y) hc (tail_range Q e x)
  rw [sub_sub_sub_cancel_left,norm_sub_rev (weight Q w x)] at h₂
  have h₃ := h₂.trans (add_le_add (weight_move Q hw y x) (tail_move Q e y x))
  unfold blend
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans (by linarith only))

lemma blend_moves (Q : Window d) (e : Exterior) (hw : 1 ≤ w) {K : NNReal}
    (hm : LipschitzWith K m) : Moves (blend Q e w m) (7 + 4*K) := by
  intro y x
  refine (blend_change Q e hw m y x).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm.norm_sub_le y x) (by norm_num))

lemma local_blend_move (Q : Window d) (e : Exterior) (hw : 1 ≤ w)
    (hm : DifferentiableAt ℝ m x) :
    ∀ᶠ y in 𝓝 x, ‖blend Q e w m y - blend Q e w m x‖ ≤
      (11 + 4 * ‖fderiv ℝ m x‖) * ‖y-x‖ := by
  have he : ∀ᶠ y in 𝓝 x, ‖m y - m x - fderiv ℝ m x (y-x)‖ ≤ 1 * ‖y-x‖ :=
    hm.hasFDerivAt.isLittleO.bound zero_lt_one
  filter_upwards [he] with y hy
  have h : ‖m y - m x‖ ≤ 1 * ‖y-x‖ + ‖fderiv ℝ m x‖ * ‖y-x‖ := by
    rw [add_comm]
    exact (norm_le_insert' _ _).trans (add_le_add ((fderiv ℝ m x).le_opNorm _) hy)
  exact (blend_change Q e hw m y x).trans (by linarith only [h])

end RoundDrop.Splice.ScalarLayer
