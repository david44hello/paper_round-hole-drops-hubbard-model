-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

private lemma clamp_sub_le (u v : ℝ) :
    min (1 : ℝ) (max (-u) 0) - min (1 : ℝ) (max (-v) 0) ≤ |u - v| := by
  have huv : -u - (-v) ≤ |u - v| := by
    have h : v - u ≤ |v - u| := le_abs_self (v - u)
    rw [abs_sub_comm] at h
    linarith
  have h0 : (0 : ℝ) ≤ |u - v| := abs_nonneg _
  rcases le_total (1 : ℝ) (max (-v) 0) with hv1 | hv1
  · rw [min_eq_left hv1]
    linarith [min_le_left (1 : ℝ) (max (-u) 0)]
  · rw [min_eq_right hv1]
    rcases le_total (-v) (0 : ℝ) with hv0 | hv0
    · rw [max_eq_right hv0]
      rcases le_total (-u) (0 : ℝ) with hu0 | hu0
      · rw [max_eq_right hu0]
        linarith [min_le_right (1 : ℝ) (0 : ℝ)]
      · rw [max_eq_left hu0]
        linarith [min_le_right (1 : ℝ) (-u)]
    · rw [max_eq_left hv0]
      rcases le_total (-u) (0 : ℝ) with hu0 | hu0
      · rw [max_eq_right hu0]
        linarith [min_le_right (1 : ℝ) (0 : ℝ)]
      · rw [max_eq_left hu0]
        linarith [min_le_right (1 : ℝ) (-u)]

private lemma abs_clamp_sub_le (u v : ℝ) :
    |min (1 : ℝ) (max (-u) 0) - min (1 : ℝ) (max (-v) 0)| ≤ |u - v| := by
  rw [abs_le]
  refine ⟨?_, clamp_sub_le u v⟩
  have h := clamp_sub_le v u
  rw [abs_sub_comm] at h
  linarith

private lemma wall_lipschitz {n : ℕ} (a : Fin n) :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin n) => min (1 : ℝ) (max (-(y a)) 0)) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ => ?_
  have hcoord : |y₁ a - y₂ a| ≤ dist y₁ y₂ := by
    simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (y₁ - y₂) a
  have hclamp :
      |min (1 : ℝ) (max (-(y₁ a)) 0) - min (1 : ℝ) (max (-(y₂ a)) 0)| ≤ |y₁ a - y₂ a| :=
    abs_clamp_sub_le (y₁ a) (y₂ a)
  rw [Real.dist_eq]
  simpa using le_trans hclamp hcoord

private lemma norm_fderiv_le_of_lipschitzWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {K : NNReal} (hf : LipschitzWith K f) (x : E) :
    ‖fderiv ℝ f x‖ ≤ (K : ℝ) := by
  by_cases hdiff : DifferentiableAt ℝ f x
  · refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg K) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev : ∀ᶠ y in 𝓝 x,
          ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ (ε / ‖v‖) * ‖y - x‖ :=
        hdiff.hasFDerivAt.isLittleO.bound (div_pos hε hv_pos)
      have hmem :
          {y : E | ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ (ε / ‖v‖) * ‖y - x‖} ∈ 𝓝 x :=
        hev
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
      set t : ℝ := δ / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hδ (mul_pos two_pos hv_pos)
      set y : E := x + t • v
      have hy_sub : y - x = t • v := by
        dsimp [y]
        abel
      have hnorm_sub : ‖y - x‖ = t * ‖v‖ := by
        rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le]
      have hdist : dist y x < δ := by
        rw [dist_eq_norm, hnorm_sub]
        have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
        have ht_eq : t * ‖v‖ = δ / 2 := by
          dsimp [t]
          calc δ / (2 * ‖v‖) * ‖v‖ = (δ * ‖v‖) / (2 * ‖v‖) := by ring
            _ = δ / 2 := mul_div_mul_right δ 2 hv_ne
        linarith
      have happrox : ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ (ε / ‖v‖) * ‖y - x‖ :=
        hsub (Metric.mem_ball.mpr hdist)
      have hlip : ‖f y - f x‖ ≤ (K : ℝ) * ‖y - x‖ := by
        simpa [dist_eq_norm] using hf.dist_le_mul y x
      have htri : ‖(fderiv ℝ f x) (y - x)‖ ≤
          ‖f y - f x‖ + ‖f y - f x - (fderiv ℝ f x) (y - x)‖ := by
        calc ‖(fderiv ℝ f x) (y - x)‖
            = ‖(f y - f x) - (f y - f x - (fderiv ℝ f x) (y - x))‖ := by
              congr 1
              abel
          _ ≤ ‖f y - f x‖ + ‖f y - f x - (fderiv ℝ f x) (y - x)‖ := norm_sub_le _ _
      have hLsmul : ‖(fderiv ℝ f x) (y - x)‖ = t * ‖(fderiv ℝ f x) v‖ := by
        rw [hy_sub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le]
      have hmul : t * ‖(fderiv ℝ f x) v‖ ≤ t * ((K : ℝ) * ‖v‖ + ε) := by
        have h1 : t * ‖(fderiv ℝ f x) v‖ ≤
            (K : ℝ) * (t * ‖v‖) + (ε / ‖v‖) * (t * ‖v‖) := by
          rw [← hLsmul, ← hnorm_sub]
          linarith
        have h2 : (K : ℝ) * (t * ‖v‖) + (ε / ‖v‖) * (t * ‖v‖) =
            t * ((K : ℝ) * ‖v‖ + ε) := by
          have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
          have hεv : ε / ‖v‖ * ‖v‖ = ε := div_mul_cancel₀ ε hv_ne
          calc (K : ℝ) * (t * ‖v‖) + (ε / ‖v‖) * (t * ‖v‖)
              = (K : ℝ) * (t * ‖v‖) + t * (ε / ‖v‖ * ‖v‖) := by ring
            _ = (K : ℝ) * (t * ‖v‖) + t * ε := by rw [hεv]
            _ = t * ((K : ℝ) * ‖v‖ + ε) := by ring
        linarith
      exact le_of_mul_le_mul_left hmul ht_pos
  · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]
    exact NNReal.coe_nonneg K

/-- Inside the open unit cube, only the lower half and the central
section can contribute to the wall density. -/
theorem wall_bound {n : ℕ} (a : Fin n) (x : EuclideanSpace ℝ (Fin n))
    (hx : |x a| < 1) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => min 1 (max (-(y a)) 0)) x‖ ≤
      if x a ≤ 0 then (1:ℝ) else 0 := by
  by_cases hxa : x a ≤ 0
  · rw [ite_eq_left hxa]
    simpa using norm_fderiv_le_of_lipschitzWith (wall_lipschitz a) x
  · rw [ite_eq_right hxa]
    have hxpos : 0 < x a := not_le.mp hxa
    have hball : Metric.ball x (x a) ⊆
        {y : EuclideanSpace ℝ (Fin n) | min (1 : ℝ) (max (-(y a)) 0) = 0} := by
      intro y hy
      have hdist : dist y x < x a := Metric.mem_ball.mp hy
      have hcoord : |y a - x a| ≤ dist y x := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (y - x) a
      have hlt : |y a - x a| < x a := lt_of_le_of_lt hcoord hdist
      have hya : 0 < y a := by linarith [(abs_lt.mp hlt).1]
      have hneg : -(y a) ≤ 0 := by linarith
      change min (1 : ℝ) (max (-(y a)) 0) = 0
      rw [max_eq_right hneg, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    have hzero : (fun y : EuclideanSpace ℝ (Fin n) => min (1 : ℝ) (max (-(y a)) 0)) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball x (x a), Metric.ball_mem_nhds x hxpos, fun y hy => hball hy⟩
    have hfderiv :
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => min (1 : ℝ) (max (-(y a)) 0)) x = 0 := by
      rw [hzero.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv]
    rw [hfderiv, norm_zero]

theorem wall_integral (ρ b : ℝ) :
    (∫ t in Set.Ioo (-1:ℝ) 1, if t ≤ 0 then ρ + b * (1 - t^2) else 0) =
      ρ + 2/3 * b := by
  have hind : (fun t : ℝ => if t ≤ 0 then ρ + b * (1 - t ^ 2) else 0) =
      (Set.Iic (0 : ℝ)).indicator (fun t : ℝ => ρ + b * (1 - t ^ 2)) := by
    ext t
    simp [Set.indicator]
  have hinter : Set.Ioo (-1 : ℝ) 1 ∩ Set.Iic (0 : ℝ) = Set.Ioc (-1 : ℝ) 0 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by linarith⟩, h2⟩
  have hrew : (fun t : ℝ => ρ + b * (1 - t ^ 2)) = fun t : ℝ => (ρ + b) - b * t ^ 2 := by
    ext t
    ring
  calc
    (∫ t in Set.Ioo (-1 : ℝ) 1, if t ≤ 0 then ρ + b * (1 - t ^ 2) else 0)
        = ∫ t in Set.Ioo (-1 : ℝ) 1,
            (Set.Iic (0 : ℝ)).indicator (fun t : ℝ => ρ + b * (1 - t ^ 2)) t :=
          congrArg (fun (f : ℝ → ℝ) => ∫ t in Set.Ioo (-1 : ℝ) 1, f t) hind
    _ = ∫ t in Set.Ioc (-1 : ℝ) 0, (ρ + b * (1 - t ^ 2)) := by
          rw [setIntegral_indicator measurableSet_Iic]
          have h1 : Set.Ioo (-1 : ℝ) 1 ∩ Set.Iic (0 : ℝ) = Set.Ioc (-1 : ℝ) 0 := hinter
          have h2 : Set.Iic (0 : ℝ) ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 := by
            rw [Set.inter_comm]
            exact hinter
          simp only [h1, h2]
    _ = ∫ t in (-1 : ℝ)..0, (ρ + b * (1 - t ^ 2)) :=
          (intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)).symm
    _ = ∫ t in (-1 : ℝ)..0, ((ρ + b) - b * t ^ 2) :=
          congrArg (fun (f : ℝ → ℝ) => ∫ t in (-1 : ℝ)..0, f t) hrew
    _ = (∫ _ in (-1 : ℝ)..0, (ρ + b)) - ∫ t in (-1 : ℝ)..0, b * t ^ 2 :=
          intervalIntegral.integral_sub
            continuous_const.continuousOn.intervalIntegrable
            (continuous_const.mul (continuous_pow 2)).continuousOn.intervalIntegrable
    _ = ρ + 2 / 3 * b := by
          have hsmul : (∫ t in (-1 : ℝ)..0, b * t ^ 2) = b * ∫ t in (-1 : ℝ)..0, t ^ 2 := by
            simp only [← smul_eq_mul]
            rw [intervalIntegral.integral_smul]
          rw [intervalIntegral.integral_const, hsmul, integral_pow, smul_eq_mul]
          norm_num
          ring

end RoundDrop
