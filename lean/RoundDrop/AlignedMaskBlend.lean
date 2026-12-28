-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.AlignedMaskLine

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

namespace AlignedMask
open scoped Classical

variable {K L : NNReal} {w : ℝ} {θ : Cutoff} {u : Orbitals d} {x : Space d}

/-- The depth shift makes the interpolation start after the original
cutoff has already reached one. -/
def gate (θ : Cutoff) (Q : Window d) (w : ℝ) (x : Space d) :=
  θ.θ ((Q.depth x - w)/w)

def make (θ : Cutoff) (Q : Window d) (w : ℝ) (m : Space d → Direction) (x : Space d) :=
  blend (gate θ Q w x) (m x)

lemma gate_range (θ : Cutoff) (Q : Window d) (w : ℝ) (x : Space d) :
    gate θ Q w x ∈ Set.Icc (0:ℝ) 1 := θ.range _

lemma gate_lip (hK : LipschitzWith K θ.θ) (Q : Window d) (hw : 1 ≤ w) :
    LipschitzWith K (gate θ Q w) := by
  have hp : 0 < w := zero_lt_one.trans_le hw
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  rw [Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hp]
  refine (div_le_self (abs_nonneg _) hw).trans ?_
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (Shell.depth_lip Q).dist_le_mul x y

lemma make_lip (hK : LipschitzWith K θ.θ) (Q : Window d) (hw : 1 ≤ w)
    {m : Space d → Direction} (hm : LipschitzWith L m) :
    LipschitzWith (2*L+2*K) (make θ Q w m) := by
  apply LipschitzWith.of_dist_le_mul
  intro y x
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply]
  refine (blend_gap (gate_range θ Q w y) (gate θ Q w x) (m y) (m x) v).trans ?_
  have h1 : ‖m y-m x‖ ≤ L * dist y x := by rw [← dist_eq_norm]; exact hm.dist_le_mul _ _
  have h2 : |gate θ Q w y-gate θ Q w x| ≤ K * dist y x := by
    rw [← Real.dist_eq]
    exact (gate_lip hK Q hw).dist_le_mul _ _
  have h3 : ‖v-proj (m x) v‖ ≤ 2*‖v‖ :=
    (norm_sub_le _ _).trans (by linarith only [proj_le (m x) v])
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
      (norm_nonneg v))
    (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))).trans_eq ?_
  push_cast
  ring

lemma make_keep (θ : Cutoff) (Q : Window d) (hw : 1 ≤ w) (m : Space d → Direction)
    (hx : 3*w < Q.depth x) :
    make θ Q w m x = ContinuousLinearMap.id ℂ Spinor := by
  have h : gate θ Q w x = 1 := θ.after _
    ((le_div_iff₀ (zero_lt_one.trans_le hw)).mpr (by linarith))
  rw [make,h,blend_one]

lemma make_align (θ : Cutoff) (Q : Window d) (hw : 1 ≤ w) (m : Space d → Direction)
    (hx : Q.depth x < 2*w) (hm : 1/2 < ‖m x‖) (z : Spinor) :
    line (direction (m x)) (make θ Q w m x z) = make θ Q w m x z := by
  have h : gate θ Q w x = 0 := θ.before _
    ((div_le_one (zero_lt_one.trans_le hw)).mpr (by linarith))
  rw [make,h,blend_zero]
  exact proj_aligned hm z

lemma old_contract (hx : x ∈ u.occupied → ‖u.spin x‖ = 1) (v : Spinor) :
    ‖localLine u x v‖ ≤ ‖v‖ := by
  rw [localLine_apply,Orbitals.P]
  split
  · rename_i h
    exact SpinFrame.pauliProject_norm_le (hx h) _
  simp

lemma old_fixes (hx : x ∈ u.occupied → ‖u.spin x‖ = 1) (v : Spinor) :
    u.P x (localLine u x v) = localLine u x v := by
  rw [localLine_apply,Orbitals.P,Orbitals.P]
  split
  · rename_i h
    exact SpinFrame.pauliProject_idem (hx h) _
  rfl

/-- Only a vector fixed by the old line sees a small mismatch. At an
unoccupied point the fixed space is zero. -/
lemma mismatch (hx : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (p : Direction) (v : Spinor) (hv : u.P x v = v) :
    ‖v - proj p v‖ ≤ 2 * ‖p - u.magnet x‖ * ‖v‖ := by
  by_cases h : x ∈ u.occupied
  · have hm : u.magnet x = u.spin x := Set.indicator_of_mem h _
    have he : proj (u.spin x) v = v := by
      rw [proj,sat_unit (hx h)]
      rw [Orbitals.P,ite_eq_left h] at hv
      exact hv
    rw [hm,norm_sub_rev]
    simpa only [he] using proj_sub p (u.spin x) v
  rw [Orbitals.P,ite_eq_right h] at hv
  rw [← hv]
  simp

lemma blend_loss {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (p : Direction) (v : Spinor) (hv : u.P x v = v) :
    ‖v‖^2 ≤ ‖blend a p v‖^2 + 4*‖p-u.magnet x‖*‖v‖^2 := by
  have hg : ‖v - blend a p v‖ ≤ 2*‖p-u.magnet x‖*‖v‖ := by
    have he : v - blend a p v = (1-a) • (v - proj p v) := by
      simp only [blend_apply,smul_sub,sub_smul,one_smul]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha.1)).trans
      (mismatch hx p v hv)
  have h1 := (norm_sub_norm_le v (blend a p v)).trans hg
  linarith only [mul_le_mul_of_nonneg_right h1 (norm_nonneg v),
    sq_nonneg (‖v‖ - ‖blend a p v‖)]

end AlignedMask
end RoundDrop.Splice
