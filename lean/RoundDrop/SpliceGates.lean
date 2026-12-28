-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SplicePrice

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open HubbardSurface.Sec1
open scoped Classical
variable {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d} {w : ℝ}
  {G : Frame d Coeff} {K : NNReal}

open SpinFrame (gradSq gradSq_nonneg)
variable {m : Space d → Direction} {M : Space d → Line} {r : Space d → Spinor}
  {a ψ J : Space d → ℝ} {p : Direction} {B C R T V D : ℝ}

def loadFactor (w D B R V : ℝ) := 1 + B + R + V + (4+w^2)*D

def capFactor (C T : ℝ) := 2*(T+C+2)

lemma flag_nn (A : Set (Space d)) (x : Space d) : 0 ≤ flag A x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma base_nn (Q : Window d) (e : Exterior) (u : Orbitals d) (w : ℝ) (x : Space d) :
    0 ≤ basic Q e u w x := add_nonneg (add_nonneg
      (div_nonneg (flag_nn _ _) (sq_nonneg _)) (flag_nn _ _)) (flag_nn _ _)

lemma base_shell {x : Space d} (hx : x ∈ shell Q w) :
    1/w^2 ≤ basic Q e u w x := by
  unfold basic
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (flag_nn _ _)) (flag_nn _ _)
  rw [flag,Set.indicator_of_mem hx]

lemma turn_shell (hw : 1 ≤ w) {x : Space d} (hx : x ∈ turnZone Q w) :
    x ∈ shell Q w := ⟨(show -w ≤ w by linarith).trans hx.1,hx.2⟩

lemma turn_buffer (hw : 1 ≤ w) {x : Space d} (hx : x ∈ turnZone Q w) :
    x ∈ buffer Q w := ⟨(show -1 ≤ w by linarith).trans hx.1,hx.2⟩

lemma active_shell (ha : ScalarData θ Q e u m w T V a ψ) (hw : 1 ≤ w)
    {x : Space d} (hx : a x ≠ 0) : x ∈ shell Q w := by
  refine ⟨(lt_of_not_ge (fun h => hx (ha.outer x h))).le,?_⟩
  by_contra! hh
  have ht := ha.budget x
  rw [cut_one θ hw (show 2*w ≤ Q.depth x by linarith)] at ht
  exact hx (by nlinarith [sq_nonneg (ψ x)])

lemma product_gradient {x : Space d} (ha : DifferentiableAt ℝ a x)
    (hr : DifferentiableAt ℝ r x) (hb : ‖r x‖ ≤ 1) :
    gradSq (fun y => a y • r y) x ≤ 2 * gradSq a x + 2 * a x^2 * gradSq r x := by
  unfold gradSq
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [fderiv_fun_smul ha hr,add_apply,ContinuousLinearMap.smulRight_apply,smul_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  have hh := mul_le_of_le_one_right (norm_nonneg (fderiv ℝ a x (axis i))) hb
  rw [norm_smul,norm_smul]
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  have ht := young (a := ‖a x‖ * ‖fderiv ℝ r x (axis i)‖)
    (b := ‖fderiv ℝ a x (axis i)‖ * ‖r x‖) (by norm_num : (0:ℝ) < 1)
  rw [mul_pow ‖a x‖,Real.norm_eq_abs,sq_abs] at ht
  rw [Real.norm_eq_abs (a x)]
  linarith only [hs,ht]

lemma turn_derivative (hw : 1 ≤ w) (hc : 0 < C)
    (hr : TurnData Q u m p w C R r) (ha : ScalarData θ Q e u m w T V a ψ)
    {x : Space d} {j : ℝ} (hj : 0 ≤ j) (harea : basic Q e u w x ≤ j)
    (hpay : x ∈ buffer Q w → R * u.D₃ x ≤ j)
    (hs : x ∈ shell Q w → gradSq r x ≤ C / w^2 + R * u.D₃ x) :
    a x^2 * gradSq r x ≤ (C+1)*j := by
  have hp := mul_nonneg (show 0 ≤ C+1 by positivity) hj
  by_cases hz : a x = 0
  · simpa [hz] using hp
  have hsh := active_shell ha hw hz
  by_cases hx : Q.depth x < 0
  · have he : r =ᶠ[𝓝 x] fun _ => SpinFrame.baseSpinor p :=
      ((Shell.depth_lip Q).continuous.continuousAt.eventually
        (gt_mem_nhds hx)).mono fun _ h => hr.outside _ (le_of_lt h)
    have hzero : gradSq r x = 0 := by simp [gradSq,he.fderiv_eq]
    rwa [hzero,mul_zero]
  have h₁ := (base_shell hsh).trans harea
  have h₂ := hpay ⟨by linarith,hsh.2⟩
  refine (mul_le_of_le_one_left (gradSq_nonneg _ _)
    (pow_le_one₀ (ha.rangeA x).1 (ha.rangeA x).2)).trans ((hs hsh).trans ?_)
  rw [← mul_one_div C]
  linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,h₂]

/-- Near the antipode a direction can lose norm. If the smoothed
magnetization is too short for the turn, either the cell was empty
or its distance from the unit sphere is paid by D₃. -/
lemma turn_loss (hw : 1 ≤ w) (hp : ‖p‖ = 1)
    (hr : TurnData Q u m p w C R r) (ha : ScalarData θ Q e u m w T V a ψ)
    {x : Space d} {j : ℝ} (hj : 0 ≤ j)
    (hc : x ∈ shell Q w → ‖m x+p‖ ≤ 4/w → 1 ≤ j)
    (hd : x ∈ buffer Q w → (4+w^2) * ‖m x-u.magnet x‖^2 ≤ j)
    (hu : x ∈ u.occupied → ‖u.spin x‖ = 1) :
    a x^2 ≤ ‖a x • r x‖^2 + j := by
  by_cases hz : a x = 0
  · simp [hz,hj]
  have full : 1 ≤ j → a x^2 ≤ ‖a x • r x‖^2 + j := fun h =>
    (pow_le_one₀ (ha.rangeA x).1 (ha.rangeA x).2).trans
      (le_add_of_nonneg_of_le (sq_nonneg _) h)
  have ok : ‖r x‖ = 1 → a x^2 ≤ ‖a x • r x‖^2 + j := by
    intro h
    rw [norm_smul,h,mul_one,Real.norm_eq_abs,sq_abs]
    exact le_add_of_nonneg_right hj
  rcases le_or_gt (Q.depth x) 0 with he|he
  · exact ok (by rw [hr.outside _ he,SpinFrame.baseSpinor_norm hp])
  have hsh := active_shell ha hw hz
  rcases le_or_gt ‖m x+p‖ (4/w) with hcap|hcap
  · exact full (hc hsh hcap)
  rcases le_or_gt (1-‖m x‖) (1/w) with ht|ht
  · exact ok (hr.unit x ht hcap)
  refine full (le_trans ?_ (hd ⟨by linarith,hsh.2⟩))
  by_cases ho : x ∈ u.occupied
  · have hm : ‖u.magnet x‖ = 1 := by rw [Orbitals.magnet,Set.indicator_of_mem ho,hu ho]
    have hh := norm_sub_norm_le (u.magnet x) (m x)
    rw [hm,norm_sub_rev] at hh
    have h1 := (div_lt_iff₀ (by linarith : 0 < w)).mp (ht.trans_le hh)
    nlinarith only [sq_nonneg ‖m x-u.magnet x‖,
      (one_le_pow₀ h1.le (n := 2))]
  rw [Orbitals.magnet,Set.indicator_of_notMem ho,sub_zero]
  have ht' := ha.active x he hz
  nlinarith only [ht',sq_nonneg (w*‖m x‖)]

end RoundDrop.Splice
