-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceBuild
public import RoundDrop.SpliceQuadratic
public import RoundDrop.ShellArea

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

abbrev start (hu : u.IsState) (θ : Cutoff) (Q : Window d) (w : ℝ) :=
  (source hu u.spin).cut (Q.cut θ w)

def speedSq (M : Space d → Line) (x : Space d) (V : Line) :=
  ∑ a, ‖(diff M a x).comp V‖^2

lemma raw_fit (F : Frame d Coeff) {M : Space d → Line} {x : Space d}
    (V : Line) (hv : ∀ c, V (F.A x c) = F.A x c)
    (hb : ‖M x‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    raw (F.modify M) x ≤ (1+t)*raw F x + (1+1/t) * speedSq M x V * F.rho x := by
  unfold raw speedSq
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => (row_add _ _ ht).trans (add_le_add ?_ ?_)
  · have he := row_comp_le hb (F.D a x)
    rw [one_pow,one_mul] at he
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have he : (diff M a x).comp (F.A x) = ((diff M a x).comp V).comp (F.A x) := by
    ext c
    simp [hv]
  rw [mul_assoc,he]
  exact mul_le_mul_of_nonneg_left (row_comp_le le_rfl _) (by positivity)

lemma start_mass (hu : u.IsState) (θ : Cutoff) (Q : Window d) (w : ℝ) :
    ∀ᵐ x ∂volume, (start hu θ Q w).rho x = Q.cut θ w x ^ 2 * u.rho x := by
  filter_upwards [source_rho hu u.spin] with x hx
  rw [start,Frame.cut_rho,hx]

lemma start_fixes (hu : u.IsState) (θ : Cutoff) (Q : Window d) (w : ℝ) :
    ∀ᵐ x ∂volume, ∀ c, localLine u x ((start hu θ Q w).A x c) = (start hu θ Q w).A x c := by
  filter_upwards [source_range hu u.spin (localLine u) (Eventually.of_forall (localLine_apply u))]
    with x hx c
  change localLine u x (Q.cut θ w x • (source hu u.spin).A x c) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,hx,← RCLike.real_smul_eq_coe_smul]
  rfl

lemma cut_crude (hu : u.IsState) (hθ : LipschitzWith K θ.θ) (Q : Window d) (hw : 1 ≤ w) :
    ∀ᵐ x ∂volume, raw (start hu θ Q w) x ≤
      2 * (alpha d)⁻¹ * u.kineticAt x + 2 * (d.toNat * (K:ℝ)^2) * u.rho x := by
  have hl := Blowup.cut_lip Q hθ (zero_lt_one.trans_le hw)
  filter_upwards [old_split hu,old_price hu,source_rho hu u.spin] with x hp he hr
  let F := source hu u.spin
  have hk := priced_lower hp F x
  rw [he] at hk
  have hm : raw F x ≤ (alpha d)⁻¹ * u.kineticAt x := (le_inv_mul_iff₀ (alpha_pos d)).mpr hk
  have hk' := Blowup.grad_bound hl x
  have hK : Blowup.gradSq (Q.cut θ w) x ≤ d.toNat * (K:ℝ)^2 := by
    refine hk'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (div_le_self K.coe_nonneg hw) 2
  calc
    _ ≤ ∑ a, (2*sq (F.D a x) + 2*(dAxis a (Q.cut θ w) x)^2*F.rho x) := by
      refine Finset.sum_le_sum fun a _ => (row_add _ _ (by norm_num : (0:ℝ) < 1)).trans ?_
      rw [sq_smul,sq_smul]
      change (1+(1:ℝ))*(_*sq (F.D a x)) + (1+1/1)*(_*F.rho x) ≤ _
      have ht := mul_le_of_le_one_left (sq_pos (F.D a x))
        (pow_le_one₀ (cut_range θ Q w x).1 (cut_range θ Q w x).2 (n := 2))
      linarith only [ht]
    _ = 2*raw F x + 2*Blowup.gradSq (Q.cut θ w) x*F.rho x := by
      unfold raw Blowup.gradSq gradientSq
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ _ := by
      change _ + _ * (source hu u.spin).rho x ≤ _
      rw [hr,mul_assoc 2 (alpha d)⁻¹]
      exact add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) (hu.density_nonneg x))

lemma start_zero (hu : u.IsState) (θ : Cutoff) (hw : 1 ≤ w)
    {x : Space d} (he : Q.depth x < w) :
    (start hu θ Q w).A x = 0 ∧ ∀ a, (start hu θ Q w).D a x = 0 := by
  have hzero : Q.cut θ w =ᶠ[𝓝 x] fun _ => 0 :=
    ((Shell.depth_lip Q).continuous.continuousAt.eventually
      (gt_mem_nhds he)).mono fun _ h => cut_zero θ hw (le_of_lt h)
  constructor
  · apply ContinuousLinearMap.ext
    intro c
    simp [start,Frame.cut,cut_zero θ hw he.le]
  intro a
  apply ContinuousLinearMap.ext
  intro c
  simp [start,Frame.cut,dAxis,hzero.fderiv_eq,cut_zero θ hw he.le]

namespace Plan
variable (P : Plan θ Q e u w)

/-- Only the turning derivative applied to the original line is charged. -/
lemma mass_loss (hu : u.IsState) :
    ∀ᵐ x ∂volume, ∀ t : ℝ,
    (∀ v : Spinor, u.P x v = v → ‖v‖^2 ≤ ‖P.M x v‖^2 + t*‖v‖^2) →
      (start hu θ Q w).rho x ≤ (P.patch hu).rho x + t*(start hu θ Q w).rho x := by
  filter_upwards [start_fixes hu θ Q w] with x hx t h
  let A := (start hu θ Q w).A x
  refine hasSum_le ?_ (row_sq standard A)
    ((row_sq standard ((P.M x).comp A)).add ((row_sq standard A).mul_left t))
  intro i
  exact h _ ((localLine_apply _ _ _).symm.trans (hx _))

lemma patch_equal (hw : 1 ≤ w) (hu : u.IsState) :
    ∀ᵐ x ∂volume, x ∉ turnZone Q w →
      (P.patch hu).A x = (start hu θ Q w).A x ∧
      ∀ a, (P.patch hu).D a x = (start hu θ Q w).D a x := by
  have hd := (Shell.depth_lip Q).continuous
  filter_upwards with x hx
  change ¬(w ≤ Q.depth x ∧ Q.depth x ≤ 3*w) at hx
  by_cases he : Q.depth x < w
  · obtain ⟨ha,hg⟩ := start_zero hu θ hw he
    change P.M x ∘L (start hu θ Q w).A x = _ ∧ ∀ a,
      P.M x ∘L (start hu θ Q w).D a x + diff P.M a x ∘L (start hu θ Q w).A x = _
    simp [ha,hg]
  have ho : 3*w < Q.depth x := lt_of_not_ge (fun h => hx ⟨le_of_not_gt he,h⟩)
  have hid : P.M =ᶠ[𝓝 x] fun _ => ContinuousLinearMap.id ℂ Spinor :=
    (hd.continuousAt.eventually (lt_mem_nhds ho)).mono fun y hy => P.keep y hy
  simp [patch,edited,Frame.modify,diff,hid.fderiv_eq,P.keep x ho,start]

lemma patch_priced (hw : 1 ≤ w) (hu : u.IsState) (hg : Sea P.b G) :
    ∀ᵐ x ∂volume, x ∉ turnZone Q w →
      priced (P.patch hu) ((P.assembly hu G).P x) x ≤
        priced (start hu θ Q w) (localLine u x) x := by
  filter_upwards [P.patch_equal hw hu,P.oldLine,P.normalized,hu.unit,old_split hu,
      P.assembly_support hu hg] with x hx ho hn hu' hsplit hsupport h
  unfold priced
  simp_rw [(hx h).2]
  by_cases hh : w ≤ Q.depth x
  · have he : 3*w < Q.depth x := lt_of_not_ge (fun h' => h ⟨hh,h'⟩)
    by_cases ha : x ∈ (P.assembly hu G).occupied
    · by_cases huO : x ∈ u.occupied
      · let b := SpinFrame.baseSpinor (u.spin x)
        have hfix := ho (by rw [cut_one θ hw (show 2*w ≤ Q.depth x by linarith)]; norm_num) b
        have h' : u.P x b = b := by
          rw [Orbitals.P,ite_eq_left huO]
          exact SpinFrame.baseSpinor_fix (hu' huO)
        rw [P.keep x he,h'] at hfix
        have hn' : P.n x = u.spin x :=
          (SpinFrame.bloch_eq_of_pauliProject_eq_self hn
            (SpinFrame.baseSpinor_norm (hu' huO)) hfix).symm.trans
              (SpinFrame.baseSpinor_bloch (hu' huO))
        have heq : (P.assembly hu G).P x = localLine u x := by
          rw [Frame.P,ite_eq_left ha,localLine,ite_eq_left huO]
          exact congrArg line hn'
        rw [heq]
      rcases hsupport ha with hact|hb
      · exact False.elim (huO hact.2)
      exact False.elim (hb (P.envelope_zero hw (by linarith)))
    rw [Frame.P,ite_eq_right ha]
    exact Finset.sum_le_sum fun a _ => cost_zero_le hsplit _
  simp only [(start_zero hu θ hw (Q := Q) (x := x) (lt_of_not_ge hh)).2,costSq]
  simp [sq]

end Plan
end RoundDrop.Splice
