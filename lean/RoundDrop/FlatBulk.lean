-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Dirichlet
public import RoundDrop.Tilt
public import OptimalBalls.Remainder

@[expose] public section
noncomputable section
namespace RoundDrop.Flat

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface.Sec1 MeasureTheory
open OptimalBalls

/-- Changing from Fourier frequency to momentum gives the pressure power law. -/
private lemma seaEnergy_fermi (d : Dim) {θ : ℝ} (hθ : 0 ≤ θ) :
    seaEnergy d.toNat θ = fermiL1 d * θ ^ (1 + d.toReal / 2) := by
  have hp : 0 < 2 * Real.pi := by positivity
  let f := fun p : Space d => max (θ - ‖p‖ ^ 2) 0
  calc
    _ = ∫ x : Space d, f ((2 * Real.pi) • x) := by
      simp only [seaEnergy, kin, f, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    _ = SpinFrame.seaExcessMom d θ := by
      rw [Contact.scale_integral hp f, SpinFrame.seaExcessMom, HubbardPlane.momMeasure,
        integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    _ = _ := SpinFrame.seaExcessMom_eq_fermiL1 d hθ

/-- The bulk Weyl term has the critical pressure and its slope is the critical density. -/
theorem bulk (d : Dim) : Bulk d := by
  have hk := kappaConst_pos d
  have hW : weylConst 1 d.toNat = fermiL1 d := by
    simpa only [weylConst, seaEnergy, Real.rpow_one, Real.one_rpow, mul_one] using
      seaEnergy_fermi d zero_le_one
  have hd : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
  unfold Bulk lead
  rw [hW, hd]
  constructor
  · exact (seaEnergy_fermi d hk.le).symm.trans (pressure_value d)
  · refine (((hasDerivAt_id' (kappaConst d)).rpow_const (p := 1 + d.toReal / 2)
      (Or.inl hk.ne')).const_mul (fermiL1 d)).congr_deriv ?_
    rw [one_mul, add_sub_cancel_left, ← mul_assoc, mul_comm (fermiL1 d),
      one_add_half_d_mul_L_one_eq_rhoStar]

private lemma density_one (n : ℕ) :
    seaDensity n 1 = volume.real (Metric.ball (0 : E n) (1 / (2 * Real.pi))) := by
  apply congrArg volume.real
  ext ξ
  have hp : 0 < 2 * Real.pi := by positivity
  simp only [Set.mem_ofPred_eq, mem_ball_zero_iff, kin]
  rw [sq_lt_one_iff₀ (mul_nonneg hp.le (norm_nonneg ξ)), lt_div_iff₀ hp, mul_comm ‖ξ‖]

/-- The tangential Weyl constant in dimension two. -/
theorem weyl2 : weylConst 1 1 = 2 / (3 * Real.pi) := by
  rw [weylConst_one_eq (by decide), density_one, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp [E]),
    finrank_euclideanSpace_fin, pow_one, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

/-- The tangential Weyl constant in dimension three. -/
theorem weyl3 : weylConst 1 2 = 1 / (8 * Real.pi) := by
  rw [weylConst_one_eq (by decide), density_one, measureReal_def,
    EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  norm_num
  field_simp
  ring

end RoundDrop.Flat
