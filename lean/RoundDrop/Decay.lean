-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import OptimalBalls.LocalScale

@[expose] public section
noncomputable section
namespace RoundDrop.Decay

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open OptimalBalls

variable {d : ℕ} {K : Set (E d)} {S : Set (E d → ℝ)}

def extensions (f : E d → ℝ) : E d → ℂ := Complex.ofRealCLM ∘ f

lemma moment {f : E d → ℝ} (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (k n : ℕ) :
    Integrable (fun v => ‖v‖^k * ‖iteratedFDeriv ℝ n (extensions f) v‖) volume := by
  have hf : ContDiff ℝ ∞ (extensions f) := Complex.ofRealCLM.contDiff.comp hc
  have ht : HasCompactSupport (extensions f) := hs.comp_left (map_zero Complex.ofRealCLM)
  exact ((continuous_norm.pow k).mul (hf.continuous_iteratedFDeriv (by simp)).norm).integrable_of_hasCompactSupport
    (ht.iteratedFDeriv n).norm.mul_left

lemma derivative_integral (hK : IsCompact K) {f : E d → ℝ} (hc : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ K) {n : ℕ} {C : ℝ}
    (hb : ∀ v, ‖iteratedFDeriv ℝ n f v‖ ≤ C) :
    (∫ v, ‖iteratedFDeriv ℝ n (extensions f) v‖) ≤ volume.real K * (‖Complex.ofRealCLM‖ * C) := by
  have he : tsupport (extensions f) ⊆ K :=
    (tsupport_comp_subset (map_zero Complex.ofRealCLM) _).trans hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun v hv => ?_)]
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrableOn_const (C := ‖Complex.ofRealCLM‖ * C) hK.measure_lt_top.ne) (Eventually.of_forall fun v => ?_)).trans_eq ?_
    · exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hc.contDiffAt
        (n := n) (by simp)).trans (mul_le_mul_of_nonneg_left (hb v) (norm_nonneg _))
    rw [setIntegral_const,smul_eq_mul]
  exact norm_eq_zero.mpr (Function.notMem_support.mp (fun ha =>
    hv (he (support_iteratedFDeriv_subset n ha))))

lemma power_bound (hK : IsCompact K)
    (hs : ∀ f ∈ S, ContDiff ℝ ∞ f ∧ tsupport f ⊆ K)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ f ∈ S, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ f ∈ S, ∀ q : E d, ‖q‖^n * ‖𝓕 (extensions f) q‖ ≤ B := by
  choose C hC using hb
  let A (p : ℕ × ℕ) := volume.real K * (‖Complex.ofRealCLM‖ * C p.2)
  let T := Finset.range 1 ×ˢ Finset.range (n+1)
  let B := (2:ℝ)^n * ∑ p ∈ T, A p
  refine ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),fun f hf q => ?_⟩
  obtain ⟨hc,ht⟩ := hs f hf
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) ht
  have hsm : ContDiff ℝ ∞ (extensions f) := Complex.ofRealCLM.contDiff.comp hc
  have hh := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (0:ℕ∞)) (k := 0)
    (n := n) (N := ⊤) hsm (fun k n _ _ => moment hc hfc k n) (by simp) le_top q
  simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,mul_zero,zero_add,pow_zero,one_mul] at hh
  refine hh.trans (le_trans ?_ (le_max_right _ B))
  unfold B
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun p hp => ?_
  have hz : p.1 = 0 := by simpa using (Finset.mem_product.mp hp).1
  simp only [hz,pow_zero,one_mul]
  exact derivative_integral hK hc ht (hC p.2 f hf)

theorem uniform (hK : IsCompact K)
    (hs : ∀ f ∈ S, ContDiff ℝ ∞ f ∧ tsupport f ⊆ K)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ f ∈ S, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ f ∈ S, ∀ q : E d,
      ‖𝓕 (fun x => (f x : ℂ)) q‖ ≤ A * (1 + ‖q‖) ^ (-(n : ℝ)) := by
  obtain ⟨B,hB,h⟩ := power_bound hK hs hb n
  obtain ⟨D,hD,h'⟩ := power_bound hK hs hb 0
  refine ⟨2^n * max B D,by positivity,fun f hf q => ?_⟩
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,le_div_iff₀ (by positivity),
    mul_comm]
  rcases le_total ‖q‖ 1 with hq|hq
  · have hd := h' f hf q
    rw [pow_zero,one_mul] at hd
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) n)
      (hd.trans (le_max_right _ _)) (norm_nonneg _) (by positivity)
  calc
    _ ≤ (2*‖q‖)^n * ‖𝓕 (extensions f) q‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h f hf q).trans (le_max_left _ _)) (by positivity)

end RoundDrop.Decay
