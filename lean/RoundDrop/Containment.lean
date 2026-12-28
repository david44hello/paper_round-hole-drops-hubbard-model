-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Geometry

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

/-- A dimension-independent criterion for passing from a small symmetric
difference to the outer inclusion, with a quantitative volume threshold. -/
theorem containment (hρ : 0 < rhoStarConst d) {δ ζ : ℝ} (hd : 0 < δ) (hz : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ (F : Tuple d n) (y : Space d),
      HubbardRegion.support (whole d) F =ᵐ[volume] phase F →
      LowerDensity (whole d) F (fun _ => True) δ →
      volume (symmDiff (phase F) (dropBall d n y)) ≤ ENNReal.ofReal (η*n) →
      HubbardRegion.support (whole d) F ⊆ Metric.ball y ((1+ζ) * (stretch d n * radius d)) := by
  let r := ζ * radius d / 2
  have hr : 0 < r := half_pos (mul_pos hz (radius_pos hρ))
  let B := min (rhoStarConst d)⁻¹ (δ * r^d.toNat)
  have hB : 0 < B := lt_min (inv_pos.mpr hρ) (mul_pos hd (pow_pos hr _))
  refine ⟨B/2, half_pos hB, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (stretch_large d).eventually (eventually_ge_atTop (1/r))] with n hn ht
  intro F y he hl hv
  have hj : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hsmall : volume (symmDiff (phase F) (dropBall d n y)) < volume (dropBall d n y) := by
    apply hv.trans_lt
    refine lt_of_lt_of_le ?_ (ENNReal.ofReal_toReal_le (a := volume (dropBall d n y)))
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    change B / 2 * n < volume.real (dropBall d n y)
    rw [drop_volume hρ hn, mul_comm (n:ℝ)]
    exact mul_lt_mul_of_pos_right ((half_lt_self hB).trans_le (min_le_left _ _)) hj
  have hgap : volume (symmDiff (phase F) (dropBall d n y)) <
      ENNReal.ofReal (δ * (r * stretch d n)^d.toNat) := by
    apply hv.trans_lt
    rw [mul_pow, show stretch d n ^ d.toNat = (n:ℝ) from scale_pow (Nat.cast_nonneg _) d,
      ← mul_assoc]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    exact mul_lt_mul_of_pos_right ((half_lt_self hB).trans_le (min_le_right _ _)) hj
  have hs : 1 ≤ r * stretch d n := (div_le_iff₀' hr).mp ht
  have h := support_trap he hl hs (y := y) (R := stretch d n * radius d) hsmall hgap
  rwa [show (1+ζ) * (stretch d n * radius d) =
    stretch d n * radius d + 2 * (r * stretch d n) by unfold r; ring]

/-- Relative volume approximation with a free center, before Hausdorff
control and the density estimate. -/
def PhaseLimit (d : Dim) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ F : Tuple d n, Minimizes (whole d) F →
    ∃ y : Space d, volume (symmDiff (phase F) (dropBall d n y)) ≤ ENNReal.ofReal (η*n)

/-- Lemma 7.3 in the uniform epsilon form. -/
def UniformDensity (d : Dim) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ F : Tuple d n, Minimizes (whole d) F →
    discrepancy F (phase F) ≤ η*n

end RoundDrop
