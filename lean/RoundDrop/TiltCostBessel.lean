-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostSpin

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open HubbardRegion.Discrete

variable {j : ℕ} {η : ℝ}

def correction (j : ℕ) (η : ℝ) := (1 + Real.sqrt j * η)⁻¹

lemma correction_bounds (j : ℕ) (he : 0 < η) :
    correction j η ∈ Set.Ioc (0:ℝ) 1 := by
  unfold correction
  exact ⟨by positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

/-- A common scalar restores the Pauli bound for the sampled vectors
without changing the spin line. -/
lemma correct_family {G H : Fin j → Wave d} (ho : Orthonormal ℂ G)
    (he : 0 < η) (hd : ∀ i, dist (H i) (G i) ≤ η) :
    (∀ v : Wave d, ∑ i, ‖⟪v,correction j η • H i⟫_ℂ‖^2 ≤ ‖v‖^2) ∧
    ∀ i, dist (correction j η • H i) (G i) ≤ (1+Real.sqrt j) * η := by
  let t := correction j η
  obtain ⟨ht,ht'⟩ := correction_bounds j he
  have heq : t * (1 + Real.sqrt j * η) = 1 := inv_mul_cancel₀ (by positivity)
  constructor
  · intro v
    let a : EuclideanSpace ℂ (Fin j) := WithLp.toLp 2 (fun i => ⟪v,G i⟫_ℂ)
    let b : EuclideanSpace ℂ (Fin j) := WithLp.toLp 2 (fun i => ⟪v,H i⟫_ℂ)
    have ha : ‖a‖ ≤ ‖v‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      refine le_trans ?_ (ho.sum_inner_products_le (x := v) (s := Finset.univ))
      exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (norm_inner_symm _ _))
    have hb : ‖b-a‖ ≤ Real.sqrt j * (‖v‖*η) := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
        mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
      calc
        _ ≤ ∑ _ : Fin j, (‖v‖*η)^2 := by
          refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          change ‖⟪v,H i⟫_ℂ - ⟪v,G i⟫_ℂ‖ ≤ _
          rw [← inner_sub_right]
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hd i) (norm_nonneg _))
        _ = _ := by simp
    have hc : t * ‖b‖ ≤ ‖v‖ := by
      calc
        _ ≤ t * (Real.sqrt j * (‖v‖*η) + ‖v‖) :=
          mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add b a).trans (add_le_add hb ha)) ht.le
        _ = ‖v‖ := by linarith only [congrArg (· * ‖v‖) heq]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,norm_mul,
      RCLike.norm_ofReal,abs_of_pos ht,mul_pow,← Finset.mul_sum]
    have h := pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg b)) hc 2
    rw [mul_pow,EuclideanSpace.norm_sq_eq] at h
    exact h
  intro i
  have hmul : 1-t ≤ Real.sqrt j * η := by
    have hle := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ Real.sqrt j * η)
    change t * _ ≤ _ at hle
    linarith only [heq,hle]
  rw [dist_eq_norm,show correction j η • H i - G i =
      t • (H i - G i) - (1-t) • G i by unfold t; module]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (sub_nonneg.mpr ht'),
    ho.norm_eq_one i,mul_one,← dist_eq_norm]
  have hb := mul_le_mul ht' (hd i) dist_nonneg zero_le_one
  change t * _ ≤ _ at hb
  linarith only [hb,hmul]

variable {R : ℝ} {T : Finset (Site d)} {v w : Site d → Spinor}

lemma lift_mem (hr : 0 < R) (hv : Off T v) : MemLp (scaled d R (locate d R) v) 2 volume :=
  scaled_mem (mesh_whole d hr) hv

lemma lift_pair (hr : 0 < R) (hv : Off T v) (hw : Off T w) :
    ⟪(lift_mem hr hv).toLp _,(lift_mem hr hw).toLp _⟫_ℂ = ∑ x ∈ T, ⟪v x,w x⟫_ℂ := by
  have hf : Off T (fun z => ⟪v z,w z⟫_ℂ) := fun z hz => by simp [hv z hz]
  rw [Direct.gram_pair,← (mesh_whole d hr).scaled_integral hf]
  apply integral_congr_ae
  filter_upwards with x
  unfold scaled
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) _ (v _),
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ (w _),
    inner_smul_real_left,inner_smul_real_right,smul_smul,← sq,Real.sq_sqrt (by positivity)]

lemma lift_norm (hr : 0 < R) (hv : Off T v) :
    ‖(lift_mem hr hv).toLp _‖^2 = ∑ x ∈ T, ‖v x‖^2 := by
  have h := congrArg Complex.re (lift_pair hr hv hv)
  simpa only [Complex.re_sum,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] using h

/-- Transfer continuum Bessel to the finite matrix, testing against
the isometric step-function lift of an arbitrary lattice vector. -/
lemma lift_bessel (hr : 0 < R) {w : Fin j → Site d → Spinor} (hw : ∀ i, Off T (w i))
    (hb : ∀ b : Wave d, ∑ i, ‖⟪b,(lift_mem hr (hw i)).toLp _⟫_ℂ‖^2 ≤ ‖b‖^2)
    (φ : Site d → Fin 2 → ℂ) :
    ∑ i, ‖∑ x ∈ T, star (φ x) ⬝ᵥ (w i x).ofLp‖^2 ≤ ∑ x ∈ T, HubbardPlane.sq2 (φ x) := by
  let v : Site d → Spinor := fun x => if x ∈ T then WithLp.toLp 2 (φ x) else 0
  have hv : Off T v := fun x hx => by simp [v,hx]
  have h := hb ((lift_mem hr hv).toLp _)
  rw [lift_norm hr hv] at h
  simp_rw [fun i => lift_pair hr hv (hw i)] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    simp [v,hx]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [v,hx,HubbardPlane.sq2]

end RoundDrop.TiltCost
