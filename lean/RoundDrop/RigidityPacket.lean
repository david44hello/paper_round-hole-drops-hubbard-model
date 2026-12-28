-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityTrace

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

set_option maxHeartbeats 800000

variable {d : Dim} {n : ℕ} {B : Set (Space d)} {z : Spinor}

lemma test_l1 (hB : MeasurableSet B) (hfin : volume B ≠ ⊤) {e : Wave d}
    (he : ∀ᵐ x ∂volume, x ∉ B → e x = 0) : Integrable (⇑e) volume := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hfin
  refine ((integrable_indicator_iff hB).mpr
    (((Lp.memLp e).restrict B).integrable one_le_two)).congr ?_
  filter_upwards [he] with x hx
  by_cases hm : x ∈ B
  · exact Set.indicator_of_mem hm _
  rw [Set.indicator_of_notMem hm,hx hm]

def packet (z : Spinor) (f : Scalar d) (e : Wave d) : Wave d :=
  ∫ x, ⟪z,e x⟫_ℂ • row z x f

lemma packet_int (hz : ‖z‖ = 1) (f : Scalar d) {e : Wave d} (he : Integrable (⇑e) volume) :
    Integrable (fun x => ⟪z,e x⟫_ℂ • row z x f) volume := by
  refine ((he.const_inner (𝕜 := ℂ) z).norm.mul_const ‖f‖).mono'
    ((he.const_inner (𝕜 := ℂ) z).aestronglyMeasurable.smul (row_cont z hz f).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by simp only [norm_smul,row_norm z hz,le_refl]

lemma packet_row (hz : ‖z‖ = 1) (f : Scalar d) {e : Wave d} (he : Integrable (⇑e) volume)
    (v : Wave d) : ⟪v,packet z f e⟫_ℂ =
      ∫ ξ, ⟪v ξ, (f ξ * ⟪z,(𝓕 e : Wave d) ξ⟫_ℂ) • z⟫_ℂ := by
  have hi := testProduct_int v z f
  have eq := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
    Real.continuous_fourierChar continuous_inner hi he
  rw [flip_innerₗ] at eq
  change (∫ x, 𝓕 (testProduct v z f) x • e x) =
    ∫ ξ, testProduct v z f ξ • 𝓕 (⇑e) ξ at eq
  have hm : Integrable (fun x => 𝓕 (testProduct v z f) x • e x) volume := by
    refine (he.norm.const_mul (∫ ξ, ‖testProduct v z f ξ‖)).mono'
      ((VectorFourier.fourierIntegral_continuous (L := innerₗ (Space d))
        Real.continuous_fourierChar continuous_inner hi).aestronglyMeasurable.smul
        he.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _))
  have hm' : Integrable (fun ξ => testProduct v z f ξ • 𝓕 (⇑e) ξ) volume := by
    refine (hi.norm.mul_const (∫ x, ‖e x‖)).mono' (hi.aestronglyMeasurable.smul
      (VectorFourier.fourierIntegral_continuous (L := innerₗ (Space d))
        Real.continuous_fourierChar continuous_inner he).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ξ => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _))
  have hft := Plancherel.forward_ae he (Lp.memLp e)
  rw [show (Lp.memLp e).toLp (⇑e) = e from Lp.ext (Lp.memLp e).coeFn_toLp] at hft
  rw [packet, ← integral_inner (packet_int hz f he)]
  have hflip := congrArg (fun u => ⟪z,u⟫_ℂ) eq
  rw [← integral_inner hm, ← integral_inner hm'] at hflip
  refine Eq.trans ?_ (hflip.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [inner_smul_right,row_inner,inner_smul_right,mul_comm]
  apply integral_congr_ae
  filter_upwards [hft] with ξ hx
  simp only [hx,testProduct,inner_smul_right]
  ring

lemma packet_ae (hz : ‖z‖ = 1) (f : Scalar d) {e : Wave d} (he : Integrable (⇑e) volume) :
    ⇑(packet z f e) =ᵐ[volume] fun ξ => (f ξ * ⟪z,(𝓕 e : Wave d) ξ⟫_ℂ) • z := by
  have hft := Plancherel.forward_ae he (Lp.memLp e)
  rw [show (Lp.memLp e).toLp (⇑e) = e from Lp.ext (Lp.memLp e).coeFn_toLp] at hft
  let C := ∫ x, ‖e x‖
  let g := fun ξ => (f ξ * ⟪z,(𝓕 e : Wave d) ξ⟫_ℂ) • z
  have hg : MemLp g 2 volume := by
    refine ((Lp.memLp f).norm.mul_const C).mono'
      (((Lp.aestronglyMeasurable f).mul ((Lp.memLp (𝓕 e)).const_inner (𝕜 := ℂ) z).aestronglyMeasurable).smul
        aestronglyMeasurable_const) ?_
    filter_upwards [hft] with ξ hx
    simp only [g,hx,norm_smul,hz,mul_one,norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (by rw [hz, one_mul]; exact Real.norm_fourier_le_integral_norm _ _)) (norm_nonneg _)
  have hh : packet z f e = hg.toLp g := by
    apply ext_inner_left ℂ
    intro v
    rw [packet_row hz f he, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with ξ hx
    rw [hx]
  exact hh.symm ▸ hg.coeFn_toLp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma row_mem (A : Wave d →L[ℂ] E) (hz : ‖z‖ = 1) (f : Scalar d)
    (hfin : volume B ≠ ⊤) :
    MemLp (fun x => A (row z x f)) 2 (volume.restrict B) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hfin
  refine (memLp_const (‖A‖ * ‖f‖)).mono'
    (A.continuous.comp (row_cont z hz f)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => (A.le_opNorm _).trans_eq (by rw [row_norm z hz])

theorem packet_trace (A : Wave d →L[ℂ] E) (hz : ‖z‖ = 1) (f : Scalar d)
    {e : Fin n → Wave d} (ho : Orthonormal ℂ e)
    (hB : MeasurableSet B) (hfin : volume B ≠ ⊤)
    (he : ∀ i, ∀ᵐ x ∂volume, x ∉ B → e i x = 0) :
    (∑ i, ‖A (packet z f (e i))‖^2) ≤ ∫ x in B, ‖A (row z x f)‖^2 := by
  refine le_trans (le_of_eq ?_) (kernel_trace ho hB hz (row_mem A hz f hfin))
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := test_l1 hB hfin (he i)
  rw [packet,← A.integral_comp_comm (packet_int hz f h1),← integral_indicator hB]
  congr 2
  apply integral_congr_ae
  filter_upwards [he i] with x hx
  by_cases hm : x ∈ B
  · rw [Set.indicator_of_mem hm,map_smul]
  simp [hm,hx hm]

end Rigidity
end RoundDrop
