-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.CompactPhase

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Compact
variable {d : Dim} {j : ℕ} {b : Space d} {g : Space d → ℝ}

lemma mass (hj : 1 ≤ j) (b : Space d) (hi : Integrable g volume) (hn : 0 ≤ᵐ[volume] g) :
    pushed g b j Set.univ = ENNReal.ofReal ((∫ x, g x) / surfaceScale d j) := by
  have hm : Measurable (fun x : Space d => (stretch d j)⁻¹ • (x-b)) := by fun_prop
  rw [pushed,Measure.smul_apply,smul_eq_mul,Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← ENNReal.ofReal_mul (inv_pos.mpr (scale_pos d hj)).le,inv_mul_eq_div]

lemma test (hj : 1 ≤ j) (b : Space d) (hi : Integrable g volume) (hn : 0 ≤ᵐ[volume] g)
    {f : Space d → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂pushed g b j) =
      (∫ x, f ((stretch d j)⁻¹ • (x-b)) * g x) / surfaceScale d j := by
  have hm : Measurable (fun x : Space d => (stretch d j)⁻¹ • (x-b)) := by fun_prop
  rw [pushed,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr (scale_pos d hj)).le,
    smul_eq_mul,inv_mul_eq_div,integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul,mul_comm]

lemma bounded_mass (hj : 1 ≤ j) (b : Space d) (hi : Integrable g volume) (hn : 0 ≤ᵐ[volume] g)
    {M : ℝ} (hM : (∫ x, g x) ≤ M * surfaceScale d j) :
    IsFiniteMeasure (pushed g b j) ∧ (pushed g b j).real Set.univ ≤ M := by
  have he := mass hj b hi hn
  refine ⟨⟨he.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [measureReal_def,he, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg_of_ae hn)
    (scale_pos d hj).le)]
  exact (div_le_iff₀ (scale_pos d hj)).mpr hM

lemma component_mass {u : Orbitals d} (h : u.IsState) (hj : 1 ≤ j) (b : Space d)
    {M : ℝ} (hM : u.defect Set.univ ≤ M * surfaceScale d j) :
    (IsFiniteMeasure (pushed u.D₁ b j) ∧ (pushed u.D₁ b j).real Set.univ ≤ M) ∧
    (IsFiniteMeasure (pushed u.D₂ b j) ∧ (pushed u.D₂ b j).real Set.univ ≤ M) ∧
    (IsFiniteMeasure (pushed u.D₃ b j) ∧ (pushed u.D₃ b j).real Set.univ ≤ M) := by
  have h₂ : 0 ≤ᵐ[volume] u.D₂ := Eventually.of_forall fun _ =>
    tsum_nonneg fun i => mul_nonneg (h.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h₃ : 0 ≤ᵐ[volume] u.D₃ := Eventually.of_forall fun _ =>
    integral_nonneg fun _ => sq_nonneg _
  have h1 := integral_nonneg_of_ae h.defect_positive
  have h2 := integral_nonneg_of_ae h₂
  have h3 := integral_nonneg_of_ae h₃
  rw [((sum_rule d) u h).2] at hM
  exact ⟨bounded_mass hj b h.band_integral.1 h.defect_positive (by linarith),
    bounded_mass hj b h.normal_integral.1 h₂ (by linarith),
    bounded_mass hj b h.translate_integrable h₃ (by linarith)⟩

end Compact

end RoundDrop
