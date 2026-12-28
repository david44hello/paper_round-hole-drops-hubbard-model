-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowBlocks
public import RoundDrop.WindowParts

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j k : ℕ} {F : Tuple d j} {e : ℕ → ℝ}

/-- Parallel part of the first weak derivative. We choose the direction
of modulation as the first coordinate axis. -/
def along (d : Dim) : Jets d →ₗ[ℂ] Wave d where
  toFun y := (y (firstAxis d)).fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma along_le (y : Jets d) : ‖along d y‖ ≤ ‖y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ‖y a‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (firstAxis d)))
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma pairing_coeff (hf : Competitor (whole d) F) (x : Wave d) (a : Coeff j) :
    ⟪x,U hf a⟫_ℂ = ⟪A hf x,a⟫_ℂ := by
  change ⟪x,∑ i, a i • occupied hf i⟫_ℂ = _
  rw [inner_sum,PiLp.inner_apply]
  simp [A,coeff,inner_smul_right,RCLike.inner_apply]

/-- A first derivative test costs only one L² error. In particular, a
large occupied component of a nearly monochromatic packet must have
large form energy, even without convergence of its projected gradient. -/
lemma test_packet (hj : 1 ≤ j) (hf : Minimizes (whole d) F)
    {x : Wave d} {y : Jets d} (h : Realizes F x y) (ha : ‖A hf.1 x‖ = 1) (z : ℂ) :
    ‖z‖ ≤ ‖x‖ * ‖T hf.1 (A hf.1 x)‖ + ‖along d y - z • x‖ := by
  let a := A hf.1 x
  have h₁ : ‖⟪z • x, U hf.1 a⟫_ℂ‖ = ‖z‖ := by
    rw [inner_smul_left,pairing_coeff]
    simp [a,inner_self_eq_norm_sq_to_K,ha]
  have hp : ⟪along d y,U hf.1 a⟫_ℂ = -⟪x,along d (T hf.1 a)⟫_ℂ :=
    parts hj hf h (U_realizes hf.1 a) (firstAxis d)
  have h₂ : ‖⟪along d y,U hf.1 a⟫_ℂ‖ ≤ ‖x‖ * ‖T hf.1 a‖ := by
    rw [hp,norm_neg]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (along_le _) (norm_nonneg _))
  have h₃ := norm_inner_le_norm (𝕜 := ℂ) (along d y - z • x) (U hf.1 a)
  rw [U_norm,show ‖a‖ = 1 from ha,mul_one,inner_sub_left,norm_sub_rev] at h₃
  have h₄ := norm_sub_norm_le ⟪z • x,U hf.1 a⟫_ℂ ⟪along d y,U hf.1 a⟫_ℂ
  rw [h₁] at h₄
  change _ ≤ ‖x‖ * ‖T hf.1 a‖ + _
  linarith only [h₂,h₃,h₄]

/-- k packets just inside the sea. Their projections are independent.
An orthonormal basis of their range can be removed from the filled sum. -/
theorem lower_block (hj : k < j) (hf : Minimizes (whole d) F) (he : Levels F e)
    (X : Coeff k →ₗ[ℂ] Wave d) (Y : Coeff k →ₗ[ℂ] Jets d)
    (hx : ∀ c, ‖X c‖ = ‖c‖) (hy : ∀ c, Realizes F (X c) (Y c))
    {t : ℝ} (ht : t < 1) (z : ℂ) (hz : 0 ≤ ‖z‖ * (1-t) - t)
    (hd : ∀ c, ‖along d (Y c) - z • X c‖ ≤ t * ‖c‖)
    (hfull : ∀ c, ‖X c - U hf.1 (A hf.1 (X c))‖ ≤ t * ‖c‖) :
    (∑ i ∈ Finset.range (j-k), e i) + k * (‖z‖ * (1-t) - t)^2 ≤
      ∑ i ∈ Finset.range j, e i := by
  let B := (A hf.1).comp X
  have hB (c) : (1-t) * ‖c‖ ≤ ‖B c‖ := by
    have h := (norm_sub_norm_le (X c) (U hf.1 (A hf.1 (X c)))).trans (hfull c)
    rw [hx, U_norm] at h
    change _ ≤ ‖A hf.1 (X c)‖
    linarith only [h]
  obtain ⟨c,hc⟩ := range_frame B (injective_of_lower B (sub_pos.mpr ht) hB)
  refine le_trans (add_le_add le_rfl ?_) (remove_block hj hf he hc)
  have hb (i : Fin k) : ‖z‖ * (1-t) - t ≤ ‖T hf.1 (B (c i))‖ := by
    have h₁ := test_packet (by omega) hf (hy (c i)) (hc.1 i) z
    rw [hx] at h₁
    have h₂ := hB (c i)
    rw [hc.1 i] at h₂
    have hp : 0 < ‖c i‖ := norm_pos_iff.mpr (by
      intro h
      have ht' := hc.1 i
      simp [h] at ht')
    apply le_of_mul_le_mul_right _ hp
    change _ ≤ ‖T hf.1 (A hf.1 (X (c i)))‖ * _
    linarith only [h₁,hd (c i),mul_le_mul_of_nonneg_left h₂ (norm_nonneg z)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => pow_le_pow_left₀ hz (hb i) 2)

end RoundDrop.SpectralWindow
