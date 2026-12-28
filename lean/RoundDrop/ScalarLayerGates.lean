-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceProfiles

@[expose] public section
noncomputable section
namespace RoundDrop.Splice.ScalarLayer

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Classical

variable {d : Dim} {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d}
  {m : Space d → Direction} {w D : ℝ} {x : Space d}

/-- Difference estimates with real constants, to keep the scale explicit. -/
def Moves (f : Space d → ℝ) (k : ℝ) :=
  ∀ y x, ‖f y - f x‖ ≤ k * ‖y - x‖

lemma Moves.lip {f : Space d → ℝ} {k : ℝ} (hf : Moves f k) (hk : 0 ≤ k) :
    LipschitzWith ⟨k,hk⟩ f :=
  LipschitzWith.of_dist_le_mul fun y x => by
    rw [dist_eq_norm,dist_eq_norm]
    exact hf y x

lemma mul_range {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    a * b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

lemma mul_change {a b c e : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1) :
    ‖a * b - c * e‖ ≤ ‖a - c‖ + ‖b - e‖ := by
  rw [show a*b-c*e = (a-c)*e+a*(b-e) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg ha.1,Real.norm_of_nonneg he.1]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) he.2)
    (mul_le_of_le_one_left (norm_nonneg _) ha.2)

lemma Moves.mul {f g : Space d → ℝ} {k l : ℝ} (hf : Moves f k) (hg : Moves g l)
    (rf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (rg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) :
    Moves (fun y => f y * g y) (k+l) := by
  intro y x
  rw [add_mul]
  exact (mul_change (rf y) (rg x)).trans (add_le_add (hf y x) (hg y x))

def partner (θ : Cutoff) (t : ℝ) := Real.sqrt (1 - θ.θ t ^ 2)

lemma partner_range (θ : Cutoff) (t : ℝ) : partner θ t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))⟩

lemma partner_sq (θ : Cutoff) (t : ℝ) : partner θ t ^ 2 = 1 - θ.θ t ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (θ.range t).1 (θ.range t).2))

lemma partner_zero {t : ℝ} (θ : Cutoff) (h : 2 ≤ t) : partner θ t = 0 := by
  simp [partner,θ.after t h]

lemma partner_lip (θ : Cutoff) : ∃ K : NNReal, LipschitzWith K (partner θ) := by
  obtain ⟨K,hK⟩ := θ.partner.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (1 : ℝ) 2) isCompact_Icc
  let g (t : ℝ) := min (max t 1) 2
  have hg : LipschitzWith 1 g := (LipschitzWith.id.max_const 1).min_const 2
  have hr (t : ℝ) : g t ∈ Set.Icc (1:ℝ) 2 :=
    ⟨le_min (le_max_right _ _) one_le_two,min_le_right _ _⟩
  have he (t : ℝ) : partner θ t = partner θ (g t) := by
    rcases le_total t 1 with h|h
    · unfold partner
      rw [θ.before _ h,θ.before (g t) ((min_le_left _ _).trans (max_le h le_rfl))]
    rcases le_total 2 t with h'|h'
    · rw [partner_zero θ h',partner_zero θ (le_min (h'.trans (le_max_left _ _)) le_rfl)]
    simp [g,max_eq_left h,min_eq_left h']
  refine ⟨K,LipschitzWith.of_dist_le_mul fun y x => ?_⟩
  rw [he y,he x]
  exact (hK.dist_le_mul _ (hr y) _ (hr x)).trans
    (mul_le_mul_of_nonneg_left (by simpa using hg.dist_le_mul y x) K.coe_nonneg)

/-- The two factors splitting the complementary sea between the compact
part and the exterior. Their outer transition occurs at depths [-w,-w/2]. -/
def gate (θ : Cutoff) (Q : Window d) (w : ℝ) (x : Space d) :=
  partner θ (Q.depth x / w) * partner θ (-2 * Q.depth x / w)

def outGate (θ : Cutoff) (Q : Window d) (w : ℝ) (x : Space d) :=
  θ.θ (-2 * Q.depth x / w)

lemma gate_range (θ : Cutoff) (Q : Window d) (w : ℝ) (x : Space d) :
    gate θ Q w x ∈ Set.Icc (0:ℝ) 1 :=
  mul_range (partner_range θ _) (partner_range θ _)

lemma out_range (θ : Cutoff) (Q : Window d) (w : ℝ) (x : Space d) :
    outGate θ Q w x ∈ Set.Icc (0:ℝ) 1 := θ.range _

lemma gate_outer (θ : Cutoff) (hw : 1 ≤ w) (hx : Q.depth x ≤ -w) :
    gate θ Q w x = 0 ∧ outGate θ Q w x = 1 := by
  have h : 2 ≤ -2 * Q.depth x / w :=
    (le_div_iff₀ (by linarith : 0 < w)).mpr (by linarith)
  simp only [gate,outGate,partner_zero θ h,θ.after _ h,mul_zero,and_self]

lemma gate_inner (θ : Cutoff) (hw : 1 ≤ w) (hx : -w/2 ≤ Q.depth x) :
    outGate θ Q w x = 0 :=
  θ.before _ ((div_le_one (by linarith : 0 < w)).mpr (by linarith))

lemma gate_deep (θ : Cutoff) (hw : 1 ≤ w) (hx : 2*w ≤ Q.depth x) :
    gate θ Q w x = 0 ∧ outGate θ Q w x = 0 := by
  refine ⟨?_,gate_inner θ hw (by linarith)⟩
  rw [gate,partner_zero θ ((le_div_iff₀ (by linarith : 0 < w)).mpr hx),zero_mul]

lemma gate_sum (θ : Cutoff) (hw : 1 ≤ w) (Q : Window d) (x : Space d) :
    gate θ Q w x ^ 2 + outGate θ Q w x ^ 2 = 1 - Q.cut θ w x ^ 2 := by
  rw [gate,mul_pow,partner_sq,partner_sq]
  change (1 - Q.cut θ w x ^ 2) * (1 - outGate θ Q w x ^ 2) + _ = _
  rcases le_total (Q.depth x) w with h|h
  · rw [cut_zero θ hw h]
    ring
  rw [gate_inner θ hw (show -w/2 ≤ Q.depth x by linarith)]
  ring

lemma depth_move (Q : Window d) (y x : Space d) : ‖Q.depth y - Q.depth x‖ ≤ ‖y-x‖ := by
  simpa using (Shell.depth_lip Q).norm_sub_le y x

lemma scale_move {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hw : 1 ≤ w) (Q : Window d) (r : ℝ) :
    Moves (fun y => f (r * Q.depth y / w)) (K * |r| / w) := by
  have hw' : 0 < w := by linarith
  intro y x
  refine (hf.norm_sub_le _ _).trans ?_
  rw [← sub_div,← mul_sub,norm_div,norm_mul,Real.norm_eq_abs r,Real.norm_of_nonneg hw'.le]
  calc
    _ ≤ (K:ℝ) * (|r| * ‖y-x‖ / w) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (depth_move Q y x) (abs_nonneg _)) hw'.le) K.coe_nonneg
    _ = _ := by ring

theorem gate_moves (θ : Cutoff) : ∃ L : ℝ, 0 < L ∧ ∀ w : ℝ, 1 ≤ w → ∀ Q : Window d,
    Moves (gate θ Q w) (L/w) ∧ Moves (outGate θ Q w) (L/w) := by
  obtain ⟨K,hK⟩ := partner_lip θ
  obtain ⟨J,hJ⟩ := Blowup.cutoff_lip θ
  refine ⟨3*K + 2*J + 1,by positivity,fun w hw Q => ?_⟩
  have hw' : 0 < w := by linarith
  have hi := scale_move hK hw Q 1
  have ho := scale_move hK hw Q (-2)
  have hp := scale_move hJ hw Q (-2)
  simp only [one_mul,abs_one,mul_one] at hi
  simp only [abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ho hp
  constructor
  · intro y x
    refine (hi.mul ho (fun _ => partner_range θ _) (fun _ => partner_range θ _) y x).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [J.coe_nonneg]) hw'.le
  intro y x
  refine (hp y x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact div_le_div_of_nonneg_right (by linarith [K.coe_nonneg]) hw'.le

/-- A depth lower bound bounds the support in the original Euclidean metric. -/
lemma compact_of_outer {f : Space d → ℝ} (h : ∀ y, Q.depth y ≤ -w → f y = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall Q.z
    (Real.sqrt (∑ _i : Fin d.toNat, (Q.s+w)^2))) ?_
  intro y hy
  have hd : -w < Q.depth y := lt_of_not_ge (fun he => hy (h y he))
  rw [Shell.depth] at hd
  rw [Metric.mem_closedBall,dist_eq_norm,← Q.U.symm.norm_map (y - Q.z)]
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Real.norm_eq_abs]
  exact (Blowup.coord_le_rad Q y i).trans (by linarith)

end RoundDrop.Splice.ScalarLayer
