-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Occupation
public import RoundDrop.Temperature

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open OptimalBalls (kin qWeight qWeight_nonneg)
open RoundDrop.Compact Temperature HubbardSurface.Sec1
namespace LocalizationProof

variable {d : Dim} {u : Orbitals d}

def weight (q : Space d) := qWeight ((unitScale (kappaConst d))⁻¹ • q)

lemma weight_neg (q : Space d) : weight (-q) = weight q := by
  simp only [weight,smul_neg,qWeight,kin,norm_neg]

def diff (g : Space d → ℝ) (q ξ : Space d) := (g (ξ + q) - g ξ)^2

def symbol (q ξ : Space d) := diff high q ξ + diff low q ξ

lemma symbol_pos (q ξ : Space d) : 0 ≤ symbol q ξ := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma symbol_neg (q ξ : Space d) : symbol (-q) (ξ+q) = symbol q ξ := by
  unfold symbol diff
  rw [add_neg_cancel_right,sub_sq_comm (high ξ),sub_sq_comm (low ξ)]

lemma weighted_diff (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Space d) (u : Orbitals d), u.IsState → ∀ S : Finset ℕ,
      Integrable (fun ξ => symbol q ξ * occupation u S ξ) volume ∧
      (∫ ξ, symbol q ξ * occupation u S ξ) ≤ C * budget u * weight q := by
  have hd : 2 ≤ d.toNat := by cases d <;> decide
  obtain ⟨B,hB,hlo⟩ := rescale_low hd (kappaConst_pos d)
  obtain ⟨D,hD,hhi⟩ := rescale_high hd (kappaConst_pos d)
  have ha := alpha_pos d
  refine ⟨D * (alpha d)⁻¹ + B,by positivity,fun q u h S => ?_⟩
  have hV := budget_positive h
  have hvol := budget_volume h
  obtain ⟨hi,hm⟩ := occupation_control h S
  have hhigh : Integrable (fun ξ => diff high q ξ * occupation u S ξ) volume ∧
      (∫ ξ, diff high q ξ * occupation u S ξ) ≤ D * ((alpha d)⁻¹ * budget u) * weight q :=
    hhi q _ _ (occupation_nn h S) (fun ξ => (occupation_bound h S ξ).trans
      (hvol.trans (le_mul_of_one_le_left hV (coefficient d)))) hi hm
  have hlow : Integrable (diff low q) volume ∧
      (∫ ξ, diff low q ξ) ≤ B * weight q := hlo q
  have hf : Integrable (fun ξ => (1 + kin ξ) * occupation u S ξ) volume := hi
  have ho : Integrable (occupation u S) volume := by
    have hac : Continuous (fun ξ : Space d => (1 + kin ξ)⁻¹) := by
      apply Continuous.inv₀
      · unfold kin; fun_prop
      · intro ξ; unfold kin; positivity
    have he : occupation u S = (fun ξ => (1 + kin ξ) * occupation u S ξ) *
        (fun ξ => (1 + kin ξ)⁻¹) := by
      funext ξ
      dsimp
      field_simp [show 1 + kin ξ ≠ 0 by unfold kin; positivity]
    rw [he]
    exact hf.mul_bdd (c := 1) hac.aestronglyMeasurable (Eventually.of_forall fun ξ =>
      (Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _)))).trans_le
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))
  have hb (ξ) := (occupation_bound h S ξ).trans hvol
  have hli : Integrable (fun ξ => diff low q ξ * occupation u S ξ) volume :=
    hlow.1.mul_bdd (c := budget u) ho.aestronglyMeasurable
      (Eventually.of_forall fun ξ => (Real.norm_of_nonneg (occupation_nn h S ξ)).trans_le (hb ξ))
  have hv : (∫ ξ, diff low q ξ * occupation u S ξ) ≤ B * weight q * budget u := by
    refine (integral_mono hli (hlow.1.mul_const (budget u)) (fun ξ =>
      mul_le_mul_of_nonneg_left (hb ξ) (sq_nonneg _))).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hlow.2 hV
  simp only [symbol,add_mul]
  refine ⟨hhigh.1.add hli,?_⟩
  rw [integral_add hhigh.1 hli]
  linarith only [hhigh.2,hv]

end LocalizationProof

end RoundDrop
