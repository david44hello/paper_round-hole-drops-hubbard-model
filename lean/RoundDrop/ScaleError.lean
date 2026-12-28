-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Symbol
public import RoundDrop.Decay
import all OptimalBalls.LocalError

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open OptimalBalls (qWeight kin qWeight_nonneg testFunctions)
open RoundDrop.Compact Temperature
namespace LocalizationProof

variable {d : Dim} {f : Space d → ℝ} {L : ℝ}

def cost (f : Space d → ℝ) := ∫ q, ‖𝓕 (Decay.extensions f) q‖ * weight q

lemma weight_int (hf : Decay.extensions f ∈ testFunctions (Set.univ : Set (Space d))) :
    Integrable (fun q => ‖𝓕 (Decay.extensions f) q‖ * weight q) volume := by
  have hr : 1 ≤ unitScale (kappaConst d) := le_max_left _ _
  have hw : Measurable (weight (d := d)) :=
    OptimalBalls.measurable_qWeight.comp (continuous_const_smul _).measurable
  have ha := (OptimalBalls.integrable_fourier_poly_mul hf
    (g := fun q => (weight q : ℂ))
    (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable
    (C := 1 + (2 * Real.pi) ^ 2) (k := 2) (fun q => by
      rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ weight q from qWeight_nonneg _)]
      have h1 := OptimalBalls.qWeight_le ((unitScale (kappaConst d))⁻¹ • q)
      rw [kin_scale] at h1
      have h2 : kin q = (2 * Real.pi)^2 * ‖q‖^2 := by unfold kin; ring
      have h3 := pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hr)) (inv_le_one_of_one_le₀ hr) (n := 2)
      have hh := mul_le_of_le_one_left (show 0 ≤ kin q from sq_nonneg _) h3
      refine h1.trans ((add_le_add le_rfl hh).trans ?_)
      rw [h2]
      nlinarith [norm_nonneg q,mul_nonneg (sq_nonneg (2*Real.pi)) (norm_nonneg q)])).norm
  simpa only [norm_mul,Complex.norm_real,fun q : Space d => Real.norm_of_nonneg (show 0 ≤ weight q from qWeight_nonneg _)] using ha

lemma shift_norm (g : Space d → ℂ) (b q : Space d) :
    ‖𝓕 (fun x => g (x-b)) q‖ = ‖𝓕 g q‖ := by
  let z := Complex.exp ((↑(-2 * Real.pi * ⟪b,q⟫_ℝ) : ℂ) * Complex.I)
  have he : 𝓕 (fun x => g (x-b)) q = z * 𝓕 g q := by
    rw [Real.fourier_eq',Real.fourier_eq',← integral_const_mul,← integral_add_right_eq_self
      (fun x => Complex.exp ((↑(-2 * Real.pi * ⟪x,q⟫_ℝ) : ℂ) * Complex.I) • g (x-b)) b]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [z,inner_add_left,add_sub_cancel_right,smul_eq_mul,← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,show ‖z‖ = 1 by simp [z,Complex.norm_exp],one_mul]

lemma cost_dilate (hL : 0 < L) (b : Space d) (f : Space d → ℝ) :
    cost (fun x => f (L⁻¹ • (x-b))) =
      ∫ q, ‖𝓕 (Decay.extensions f) q‖ * qWeight ((L * unitScale (kappaConst d))⁻¹ • q) := by
  let g (p : Space d) := ‖𝓕 (Decay.extensions f) p‖ * qWeight ((L * unitScale (kappaConst d))⁻¹ • p)
  have he (q : Space d) : ‖𝓕 (Decay.extensions (fun x => f (L⁻¹ • (x-b)))) q‖ * weight q =
      L^d.toNat * g (L • q) := by
    change ‖𝓕 (fun x => (fun z => Decay.extensions f (L⁻¹ • z)) (x-b)) q‖ * weight q = _
    unfold g weight
    rw [shift_norm (fun z => Decay.extensions f (L⁻¹ • z)) b q,OptimalBalls.fourier_dilate hL (Decay.extensions f), norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (pow_pos hL _),mul_assoc,mul_inv_rev,← smul_smul,inv_smul_smul₀ hL.ne']
  unfold cost
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume g L (hR := hL.le),
    finrank_euclideanSpace_fin,smul_eq_mul,mul_inv_cancel_left₀ (pow_pos hL _).ne']

lemma log_bound {r : ℝ} (hr : 1 ≤ r) (hL : 2 ≤ L) :
    (L*r)^(-(2:ℝ)) * Real.log (L*r) ≤
      (1 + Real.log r / Real.log 2) * ((L^2)⁻¹ * Real.log L) := by
  have hp := zero_lt_one.trans_le hr
  have h : 0 < L := by linarith
  have hl := Real.log_le_log (by norm_num) hL
  have hl' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hl (div_nonneg (Real.log_nonneg hr) hl'.le)
  rw [div_mul_cancel₀ _ hl'.ne'] at hmul
  rw [Real.rpow_neg (by positivity),show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  calc
    _ ≤ (L^2)⁻¹ * Real.log (L*r) := by
      gcongr
      · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hr)
      exact le_mul_of_one_le_right h.le hr
    _ ≤ _ := by
      rw [Real.log_mul h.ne' hp.ne']
      linarith only [mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg L))]

end LocalizationProof

end RoundDrop
