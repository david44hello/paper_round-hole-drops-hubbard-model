-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Leakage
public import RoundDrop.SpinFrameSea
public import HubbardRegion.Contact.Scale

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1

theorem pressure_value (d : Dim) :
    OptimalBalls.seaEnergy d.toNat (kappaConst d) = aCost d := by
  have hp : 0 < 2 * Real.pi := by positivity
  have he := SpinFrame.seaExcessMom_kappaConst d (exchangeDensity_pos d).le
  let f := fun p : Space d => max (kappaConst d - ‖p‖^2) 0
  calc
    _ = ∫ x : Space d, f ((2 * Real.pi) • x) := by
      unfold OptimalBalls.seaEnergy OptimalBalls.kin f
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    _ = SpinFrame.seaExcessMom d (kappaConst d) := by
      rw [Contact.scale_integral hp f, SpinFrame.seaExcessMom, HubbardPlane.momMeasure,
        integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    _ = _ := he

/-- Strict slack between the kinetic coefficient and the two earlier
thresholds. The cubic case uses the proved Green function bound. -/
theorem alpha_gap (d : Dim) : 0 < alpha d - (1 - thetaVal d) := by
  cases d with
  | d2 =>
    rw [alpha_two, sub_pos, thetaVal, lt_div_iff₀ (by linarith [Real.pi_gt_three])]
    linarith [Real.pi_lt_d4]
  | d3 =>
    have hn := gamma_nonneg Dim.d3
    have hg : gamma Dim.d3 < 0.2099 := HubbardTexture.gamma_lt
    rw [alpha, thetaVal, sub_pos, lt_div_iff₀ (by linarith)]
    linarith

lemma combine_defects (x u v w α c γ : ℝ)
    (ha : 0 ≤ α) (hv : 0 ≤ v) (hw : 0 ≤ w) (hc : 0 < c) (hg : 0 < γ)
    (he : x = u - (1-α)*v) (ht : γ*v + c*w ≤ x) :
    (1+2/γ+1/c)⁻¹ * (u+v+w) ≤ x := by
  have hv' : v ≤ x/γ := (le_div_iff₀' hg).mpr
    ((le_add_of_nonneg_right (mul_nonneg hc.le hw)).trans ht)
  have hw' : w ≤ x/c := (le_div_iff₀' hc).mpr
    ((le_add_of_nonneg_left (mul_nonneg hg.le hv)).trans ht)
  rw [inv_mul_le_iff₀ (by positivity), add_mul, add_mul, one_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, mul_div_assoc]
  linarith only [he,hv',hw',mul_nonneg ha hv]

def SumRule (d : Dim) : Prop :=
  ∀ u : Orbitals d, u.IsState →
    u.excess = (∫ x, u.D₁ x) - (1-alpha d) * (∫ x, u.D₂ x) ∧
    u.defect Set.univ = (∫ x, u.D₁ x) + (∫ x, u.D₂ x) + ∫ x, u.D₃ x

/-- Quantitative estimate at the smaller kinetic coefficient in
the proof of Lemma 2.1. Extending this to all states is a separate task. -/
def TiltedBound (d : Dim) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : Orbitals d, u.IsState →
    (alpha d - (1-thetaVal d)) * (∫ x, u.D₂ x) + c * (∫ x, u.D₃ x) ≤ u.excess

theorem excess_of_tilted {d : Dim} (he : SumRule d) (ht : TiltedBound d) : ExcessBound d := by
  obtain ⟨c,hc,h⟩ := ht
  have hg := alpha_gap d
  refine ⟨(1+2/(alpha d - (1-thetaVal d))+1/c)⁻¹, by positivity, fun u hu => ?_⟩
  have hv : 0 ≤ ∫ x, u.D₂ x := integral_nonneg fun _ =>
    tsum_nonneg fun i => mul_nonneg (hu.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hw : 0 ≤ ∫ x, u.D₃ x := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  rw [(he u hu).2]
  exact combine_defects _ _ _ _ _ _ _ (alpha_pos d).le hv hw hc hg (he u hu).1 (h u hu)

end RoundDrop
