-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.StateBase
public import RoundDrop.WeakFourier

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open HubbardSurface.Sec1
namespace Orbitals
variable {d : Dim} {u : Orbitals d}

def hat (h : u.IsState) (i : ℕ) : Wave d :=
  𝓕 ((show MemLp (u.G i) 2 volume from (h.h1 i).1).toLp _)

lemma IsState.hat_mass (h : u.IsState) {i : ℕ} (hi : 0 < u.ν i) :
    (∫ ξ, ‖hat h i ξ‖^2) = 1 := by
  have hi' : MemLp (u.G i) 2 volume := (h.h1 i).1
  have he := integral_re (Closure.intInner hi' hi')
  rw [h.gram i i hi hi,ite_eq_left rfl] at he
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    RCLike.re_to_complex,Complex.ofReal_re,Complex.one_re] at he
  rw [← wave_norm (v := hat h i) (by rfl),hat,Lp.norm_fourier_eq, wave_norm hi'.coeFn_toLp]
  exact he

def channel (h : u.IsState) (g : Space d → ℝ) (i : ℕ) (ξ : Space d) :=
  g ξ ^ 2 * ‖hat h i ξ‖^2

theorem IsState.channel_integral (h : u.IsState) {g : Space d → ℝ} (hg : Continuous g)
    (i : ℕ) (hi : Integrable (channel h g i) volume) :
    Integrable (u.frequencyDensity g i) volume ∧
      (∫ x, u.frequencyDensity g i x) = ∫ ξ, channel h g i ξ := by
  have hw : u.weighted g i = (fun ξ => g ξ • hat h i ξ) := funext fun ξ => u.weighted_eq h g i ξ
  have hh : (fun ξ => ‖u.weighted g i ξ‖^2) = channel h g i := by
    funext ξ
    simp only [channel,hw,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have ha : AEStronglyMeasurable (u.weighted g i) volume := by
    rw [hw]
    exact hg.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hm : MemLp (u.weighted g i) 2 volume :=
    (memLp_two_iff_integrable_sq_norm ha).mpr (hh.symm ▸ hi)
  let v : Wave d := hm.toLp _
  have he : ‖𝓕⁻ v‖ = ‖v‖ := by
    rw [← Lp.norm_fourier_eq (𝓕⁻ v), FourierTransform.fourier_fourierInv_eq]
  change Integrable (fun x => u.frequencyDensity g i x) volume ∧ _
  simp only [frequencyDensity,dite_eq_left hm]
  refine ⟨(Lp.memLp (𝓕⁻ v)).integrable_norm_pow (p := 2) (by decide), ?_⟩
  rw [← wave_norm (v := 𝓕⁻ v) (by rfl),he]
  exact (wave_norm hm.coeFn_toLp).trans (congrArg (fun F => ∫ ξ, F ξ) hh)

lemma IsState.high_bound (h : u.IsState) (i : ℕ) :
    Integrable (u.frequencyDensity high i) volume ∧
      (∫ x, u.frequencyDensity high i x) ≤ u.gradEnergy i ∧
      (∫ x, u.frequencyDensity high i x) = (∫ ξ, channel h high i ξ) ∧
      Integrable (channel h high i) volume := by
  let g := fun ξ => OptimalBalls.kin ξ * ‖hat h i ξ‖^2
  have hk : Integrable g volume ∧ (∫ ξ, g ξ) = u.gradEnergy i :=
    WeakFourier.spectrum_L2 (h.h1 i)
  have hm : Continuous (high (d := d)) := by unfold high OptimalBalls.kin; fun_prop
  have hb (ξ) : channel h high i ξ ≤ g ξ := by
    unfold channel high g
    rw [Real.sq_sqrt (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right
      (max_le (sub_le_self _ (kappaConst_pos d).le) (sq_nonneg _)) (sq_nonneg _)
  have hi : Integrable (channel h high i) volume := by
    refine hk.1.mono' ((hm.aestronglyMeasurable.pow 2).mul
      ((Lp.aestronglyMeasurable (hat h i)).norm.pow 2)) ?_
    exact Eventually.of_forall fun ξ =>
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_le (hb ξ)
  obtain ⟨hf,he⟩ := h.channel_integral hm i hi
  exact ⟨hf,he.trans_le ((integral_mono hi hk.1 hb).trans_eq hk.2),he,hi⟩

lemma IsState.low_bound (h : u.IsState) (i : ℕ) :
    Integrable (u.frequencyDensity low i) volume ∧
      (0 < u.ν i → (∫ x, u.frequencyDensity low i x) ≤ kappaConst d) ∧
      (∫ x, u.frequencyDensity low i x) = (∫ ξ, channel h low i ξ) ∧
      Integrable (channel h low i) volume := by
  let g := fun ξ => kappaConst d * ‖hat h i ξ‖^2
  have hk : Integrable g volume :=
    ((Lp.memLp (hat h i)).integrable_norm_pow (p := 2) (by decide)).const_mul _
  have hm : Continuous (low (d := d)) := by unfold low OptimalBalls.kin; fun_prop
  have hb (ξ) : channel h low i ξ ≤ g ξ := by
    unfold channel low g
    rw [Real.sq_sqrt (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right
      (max_le (sub_le_self _ (sq_nonneg _)) (kappaConst_pos d).le) (sq_nonneg _)
  have hi : Integrable (channel h low i) volume := by
    refine hk.mono' ((hm.aestronglyMeasurable.pow 2).mul
      ((Lp.aestronglyMeasurable (hat h i)).norm.pow 2)) ?_
    exact Eventually.of_forall fun ξ =>
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_le (hb ξ)
  obtain ⟨hf,he⟩ := h.channel_integral hm i hi
  refine ⟨hf,fun hw => he.trans_le ((integral_mono hi hk hb).trans_eq ?_),he,hi⟩
  unfold g
  rw [integral_const_mul,h.hat_mass hw,mul_one]

end Orbitals

end RoundDrop
