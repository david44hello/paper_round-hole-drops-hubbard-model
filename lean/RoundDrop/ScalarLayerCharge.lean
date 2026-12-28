-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ScalarLayerBlend

@[expose] public section
noncomputable section
namespace RoundDrop.Splice.ScalarLayer

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Classical

variable {d : Dim} {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d}
  {m : Space d → Direction} {w D : ℝ} {x : Space d}

/-- A common pointwise payment, with the defect restricted to the buffer. -/
def charge (Q : Window d) (e : Exterior) (u : Orbitals d) (w D : ℝ) (x : Space d) :=
  basic Q e u w x + D * (buffer Q w).indicator u.D₃ x

lemma flag_nonneg (S : Set (Space d)) (x : Space d) : 0 ≤ flag S x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma flag_yes {S : Set (Space d)} (hx : x ∈ S) : flag S x = 1 :=
  Set.indicator_of_mem hx _

lemma flag_no {S : Set (Space d)} (hx : x ∉ S) : flag S x = 0 :=
  Set.indicator_of_notMem hx _

lemma flag_values (S : Set (Space d)) (x : Space d) : flag S x = 0 ∨ flag S x = 1 :=
  (em (x ∈ S)).elim (fun h => Or.inr (flag_yes h)) (fun h => Or.inl (flag_no h))

lemma shell_nonneg (Q : Window d) (w : ℝ) (x : Space d) : 0 ≤ flag (shell Q w) x / w^2 :=
  div_nonneg (flag_nonneg _ _) (sq_nonneg _)

lemma basic_pos (Q : Window d) (e : Exterior) (u : Orbitals d) (w : ℝ) (x : Space d) :
    0 ≤ basic Q e u w x :=
  add_nonneg (add_nonneg (shell_nonneg _ _ _) (flag_nonneg _ _)) (flag_nonneg _ _)

lemma basic_le_charge (hD : 0 < D) :
    basic Q e u w x ≤ charge Q e u w D x :=
  le_add_of_nonneg_right (mul_nonneg hD.le
    (Set.indicator_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _) _))

lemma charge_pos (hD : 0 < D) : 0 ≤ charge Q e u w D x :=
  (basic_pos _ _ _ _ _).trans (basic_le_charge hD)

lemma shell_charge (hD : 0 < D) (hx : x ∈ shell Q w) :
    1 / w^2 ≤ charge Q e u w D x := by
  refine le_trans ?_ (basic_le_charge hD)
  rw [basic,flag_yes hx]
  exact (le_add_of_nonneg_right (flag_nonneg _ _)).trans (le_add_of_nonneg_right (flag_nonneg _ _))

lemma buffer_charge (hx : x ∈ buffer Q w)
    (hm : ‖m x - u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ D * u.D₃ x) :
    ‖m x - u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ charge Q e u w D x := by
  rw [charge,Set.indicator_of_mem hx]
  exact hm.trans (le_add_of_nonneg_left (basic_pos _ _ _ _ _))

lemma cheap_wall (hD : 0 < D) (hc : 16 * charge Q e u w D x < 1) :
    x ∉ wallSet Q e w := by
  intro hx
  have h := basic_le_charge (Q := Q) (e := e) (u := u) (w := w) (x := x) hD
  rw [basic,flag_yes hx] at h
  linarith only [hc,h,shell_nonneg Q w x,flag_nonneg (mismatch Q e u) x]

lemma cheap_match (hD : 0 < D) (hc : 16 * charge Q e u w D x < 1) (hr : x ∈ rim Q) :
    flag (Q.target e) x = flag u.occupied x := by
  have hnot : x ∉ symmDiff u.occupied (Q.target e) := by
    intro hx
    have h := basic_le_charge (Q := Q) (e := e) (u := u) (w := w) (x := x) hD
    rw [basic,flag_yes (show x ∈ mismatch Q e u from ⟨hr,hx⟩)] at h
    linarith only [hc,h,shell_nonneg Q w x,flag_nonneg (wallSet Q e w) x]
  by_cases h : x ∈ u.occupied
  · have ht : x ∈ Q.target e := by
      by_contra hh
      exact hnot (Set.mem_symmDiff.mpr (Or.inl ⟨h,hh⟩))
    rw [flag_yes ht,flag_yes h]
  have ht : x ∉ Q.target e := fun hh => hnot (Set.mem_symmDiff.mpr (Or.inr ⟨hh,h⟩))
  rw [flag_no ht,flag_no h]

lemma tail_flat (hi : x ∈ Q.inside w) (hd : Q.depth x ≤ 0) (hn : x ∉ wallSet Q e w) :
    Q.tail e =ᶠ[𝓝 x] fun _ => flag (Q.target e) x := by
  cases e with
  | full => simp [Window.tail,Window.target,flag]
  | empty => simp [Window.tail,Window.target,flag]
  | half =>
    have hh : Continuous Q.height := ((height_move Q).lip zero_le_one).continuous
    have h : Q.height x < -1 ∨ 0 < Q.height x := by
      by_contra! he
      apply hn
      rw [wallSet,ite_eq_left rfl]
      exact ⟨hi,hd,he⟩
    rcases h with h|h
    · rw [flag_yes (show x ∈ Q.target .half from (show Q.height x < 0 by linarith))]
      filter_upwards [hh.continuousAt.eventually (gt_mem_nhds h)] with y hy
      change Q.height y < -1 at hy
      exact min_eq_left (le_trans (by linarith : 1 ≤ -Q.height y) (le_max_left _ _))
    rw [flag_no (show x ∉ Q.target .half from not_lt.mpr h.le)]
    filter_upwards [hh.continuousAt.eventually (lt_mem_nhds h)] with y hy
    change 0 < Q.height y at hy
    change min 1 (max (-Q.height y) 0) = 0
    rw [max_eq_right (neg_nonpos.mpr hy.le),min_eq_right zero_le_one]

lemma select_flat (hm : Continuous m) (hu : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (hs : ‖m x - u.magnet x‖^2 < 1/16) :
    select m =ᶠ[𝓝 x] fun _ => flag u.occupied x := by
  have he : ‖m x - u.magnet x‖ < 1/4 := by nlinarith
  by_cases h : x ∈ u.occupied
  · have hv : ‖u.magnet x‖ = 1 := by rw [Orbitals.magnet,Set.indicator_of_mem h,hu h]
    have hg : 3/4 < ‖m x‖ := by
      linarith only [hv,he,neg_le_abs (‖m x‖ - ‖u.magnet x‖),
        abs_norm_sub_norm_le (m x) (u.magnet x)]
    rw [flag_yes h]
    filter_upwards [hm.norm.continuousAt.eventually (lt_mem_nhds hg)] with y hy
    exact select_one (le_of_lt hy)
  rw [Orbitals.magnet,Set.indicator_of_notMem h,sub_zero] at he
  rw [flag_no h]
  filter_upwards [hm.norm.continuousAt.eventually (gt_mem_nhds he)] with y hy
  exact select_zero ((le_of_lt hy).trans (by norm_num))

lemma far_blend (e : Exterior) (m : Space d → Direction) (hw : 1 ≤ w)
    (hx : Q.depth x < -1) : blend Q e w m =ᶠ[𝓝 x] Q.tail e := by
  filter_upwards [(Shell.depth_lip Q).continuous.continuousAt.eventually
    (gt_mem_nhds hx)] with y hy
  exact blend_out e m hw ((le_of_lt hy).trans (neg_le_neg (min_le_left _ _)))

/-- At small charge the envelope is locally binary. Whenever the old state
can contribute, the local binary value is its occupancy at the base point. -/
theorem blend_flat (hD : 0 < D) (hw : 1 ≤ w) (hi : x ∈ Q.inside w)
    (hd : Q.depth x ≤ 3*w) (hc : 16 * charge Q e u w D x < 1)
    (hm : Continuous m) (hu : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (hs : ‖m x - u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ D * u.D₃ x) :
    ∃ c : ℝ, blend Q e w m =ᶠ[𝓝 x] (fun _ => c) ∧ (c = 0 ∨ c = 1) ∧
      (0 < Q.depth x → c = flag u.occupied x) := by
  rcases lt_or_ge (Q.depth x) (-1) with h|h
  · refine ⟨flag (Q.target e) x,(far_blend e m hw h).trans
      (tail_flat hi (by linarith) (cheap_wall hD hc)),flag_values _ _,fun h' => ?_⟩
    linarith
  have hb : x ∈ buffer Q w := ⟨h,hd⟩
  have ht : ‖m x - u.magnet x‖^2 < 1/16 := by
    linarith only [buffer_charge (e := e) hb hs,hc,sq_nonneg ‖fderiv ℝ m x‖]
  have hf := select_flat hm hu ht
  refine ⟨flag u.occupied x,?_,flag_values _ _,fun _ => rfl⟩
  rcases le_or_gt (Q.depth x) 0 with h'|h'
  · have hg := tail_flat hi h' (cheap_wall hD hc)
    have he := cheap_match hD hc ⟨h,h'⟩
    filter_upwards [hf,hg] with y hy hz
    change select m y = flag u.occupied x at hy
    change Q.tail e y = flag (Q.target e) x at hz
    rw [blend,hy,hz,he]
    ring
  filter_upwards [hf,(Shell.depth_lip Q).continuous.continuousAt.eventually
    (lt_mem_nhds h')] with y hy hz
  exact (blend_in e m hw (le_of_lt hz)).trans hy

end RoundDrop.Splice.ScalarLayer
