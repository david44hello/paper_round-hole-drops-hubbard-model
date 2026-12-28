-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityFar

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals
open HubbardSurface.Sec1

variable {d : Dim} {τ : ℝ}

def third (m : Space d → ℂ) (x t : Space d) :=
  Δ₃ (m x) (m (x+t)) (m (x+t+t)) (m (x+t+t+t))

def Decay (m : Space d → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x t, high x * ‖third m x t‖ ≤
    C * (1+‖t‖)^3 / (1+‖x‖)^2

lemma rad_upper (x : Space d) : rad x ≤ 8*‖x‖ :=
  mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (norm_nonneg _)

lemma large_of_norm {x : Space d} {J : ℝ} (hJ : 1 ≤ J) (hκ : kappaConst d ≤ J)
    (hx : J ≤ 2 * ‖x‖) : Large J x := by
  have hr : 3*J ≤ rad x := by
    unfold rad
    exact (show 3*J ≤ 6*‖x‖ by linarith).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (norm_nonneg _))
  have hh : J ≤ high x := by
    rw [← sq_le_sq₀ (by linarith : 0 ≤ J) (show 0 ≤ high x from Real.sqrt_nonneg _),high_sq]
    exact le_trans (by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 3*J) hr 2]) (le_max_left _ _)
  exact ⟨hh,(Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩).trans hh⟩

lemma third_le {m : Space d → ℂ} {M : ℝ} (hm : ∀ x, ‖m x‖ ≤ M) (x t : Space d) :
    ‖third m x t‖ ≤ 8*M := by
  have h1 (y) : ‖Δ₁ (m y) (m (y+t))‖ ≤ M+M :=
    (norm_sub_le _ _).trans (add_le_add (hm _) (hm _))
  have h2 (y) : ‖Δ₂ (m y) (m (y+t)) (m (y+t+t))‖ ≤ (M+M)+(M+M) :=
    (norm_sub_le _ _).trans (add_le_add (h1 _) (h1 _))
  exact (norm_sub_le _ _).trans ((add_le_add (h2 _) (h2 _)).trans_eq (by ring))

theorem ratio_decay (a : Mode d) (ht : 0 < τ) (ht' : τ ≤ 1) : Decay (ratio a τ) := by
  let M := bound d τ
  let K := 8 + kappaConst d
  have hk := kappaConst_pos d
  have hm : 0 < M := zero_lt_one.trans_le (one_bound d ht)
  have hK : 0 < K := by unfold K; positivity
  let C := max (72*M*16^3) (64*M*K^3)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,fun x t => ?_⟩
  let J := 1 + ‖x‖
  have hj : 1 ≤ J := le_add_of_nonneg_right (norm_nonneg _)
  by_cases hx : 1 + kappaConst d + 6*‖t‖ ≤ ‖x‖
  · have hκ : kappaConst d ≤ J := by unfold J; linarith [norm_nonneg t]
    have hs (v : Space d) : ‖v‖ ≤ ‖v+t‖ + ‖t‖ := by
      simpa using norm_sub_le (v+t) t
    have hL (v) (hv : J ≤ 2*‖v‖) := large_of_norm hj hκ hv
    have large : J ≤ 2*‖x+t+t+t‖ := by
      unfold J
      linarith only [hx,hk,hs x, hs (x+t), hs (x+t+t)]
    have h1 := hL x (by unfold J; linarith [norm_nonneg t])
    have h2 := hL (x+t) (by unfold J; linarith [hs x,norm_nonneg t])
    have h3 := hL (x+t+t) (by unfold J; linarith [hs x,hs (x+t),norm_nonneg t])
    refine (far_difference a ht ht' x t hj h1 h2 h3 (hL _ large)).trans ?_
    have hle : 2 * rad t ≤ 16 * (1+‖t‖) := by linarith [rad_upper t]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    calc
      _ ≤ 72*M*(16*(1+‖t‖))^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := rad_nn t; positivity) hle 3)
          (by positivity)
      _ = (72*M*16^3)*(1+‖t‖)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hsmall : 1+‖x‖ ≤ K * (1+‖t‖) := by
    unfold K
    nlinarith [norm_nonneg t]
  rw [le_div_iff₀ (by positivity : 0 < (1+‖x‖)^2)]
  calc
    _ ≤ (8 * (1+‖x‖)) * (8*M) * (1+‖x‖)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul ((high_le x).trans (by linarith [rad_upper x]))
        (third_le (ratio_bound a ht) _ _) (norm_nonneg _) (by positivity)) (sq_nonneg _)
    _ = 64*M*(1+‖x‖)^3 := by ring
    _ ≤ 64*M*(K*(1+‖t‖))^3 := by gcongr
    _ = 64*M*K^3*(1+‖t‖)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Rigidity
end RoundDrop
