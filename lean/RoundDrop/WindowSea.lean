-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowPackets
public import HubbardRegion.Pieces.Pauli

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F : Tuple d j} {p : Direction}
  {B : Set (Space d)} {η : ℝ}

lemma gamma_eq (hf : Competitor (whole d) F) (x : Wave d) :
    (pureState F).gammaForm x = ‖A hf x‖ ^ 2 := by
  unfold Orbitals.gammaForm
  rw [pure_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pure_value]
  have hi : ⟪occupied hf i,x⟫_ℂ = ∫ s, ⟪F.value i s,x s⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(tupleL2 hf i).coeFn_toLp] with s hs
    simp [occupied,hs]
  rw [← hi]
  rfl

lemma complement_sq (hf : Competitor (whole d) F) (x : Wave d) :
    ‖x - U hf (A hf x)‖^2 = ‖x‖^2 - ‖A hf x‖^2 := by
  rw [@norm_sub_sq ℂ, U_norm, pairing_coeff,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,RCLike.re_to_complex,Complex.ofReal_re]
  ring

lemma local_test (hf : Competitor (whole d) F)
    (h : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) η)
    {x : Wave d} (hx : ‖x‖ = 1) (hs : ∀ᵐ s ∂volume, s ∉ B → x s = 0) :
    |‖A hf x‖^2 - seaForm p x| ≤ η := by
  obtain ⟨t,b,ht,hq,hb⟩ := h
  have hn (a) : 0 ≤ b a := by
    have h₀ := hb a 1 (fun _ => x) (orthonormal_subsingleton_iff.mpr fun _ => hx) (fun _ => hs)
    rw [Fin.sum_univ_one] at h₀
    exact (abs_nonneg _).trans h₀
  have h₁ := hq 1 (fun _ => x) (orthonormal_subsingleton_iff.mpr fun _ => hx) (fun _ => hs)
  rw [Fin.sum_univ_one] at h₁
  change |(pureState F).gammaForm x - seaForm p x| ≤ t at h₁
  rw [gamma_eq hf x] at h₁
  exact h₁.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hn a)).trans ht)

def momentum (ξ : Space d) := (2 * Real.pi) • ξ

def spread (q : Space d) (x : Wave d) (ξ : Space d) :=
  ‖momentum ξ - q‖ ^ 2 * ‖(𝓕 x : Wave d) ξ‖ ^ 2

def spinMass (p : Direction) (x : Wave d) (ξ : Space d) :=
  ‖pauliProject p ((𝓕 x : Wave d) ξ)‖^2

lemma spin_le (hp : ‖p‖ = 1) (x : Wave d) (ξ : Space d) :
    spinMass p x ξ ≤ ‖(𝓕 x : Wave d) ξ‖ ^ 2 := by
  rw [← Pieces.pauli_contract p hp]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma band_mem (ξ : Space d) :
    ξ ∈ band d (kappaConst d) ↔ ‖momentum ξ‖ < Real.sqrt (kappaConst d) := by
  rw [Real.lt_sqrt (norm_nonneg _),momentum,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  rfl

/-- The Fourier mass on the wrong side of the sphere is controlled by
the second moment about the chosen momentum, with the exact gap squared. -/
lemma wrong_side {q : Space d} {x : Wave d} {S : Set (Space d)} {t : ℝ}
    (hp : ‖p‖ = 1) (ht : 0 < t) (hs : MeasurableSet S) (hi : Integrable (spread q x) volume)
    (h : ∀ ξ ∈ S, t ≤ ‖momentum ξ - q‖) :
    t^2 * (∫ ξ in S, spinMass p x ξ) ≤ ∫ ξ, spread q x ξ := by
  rw [← integral_indicator hs,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ hi ?_
  · filter_upwards with ξ
    exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  filter_upwards with ξ
  by_cases hξ : ξ ∈ S
  · rw [Set.indicator_of_mem hξ]
    exact mul_le_mul (pow_le_pow_left₀ ht.le (h ξ hξ) 2) (spin_le hp x ξ)
      (sq_nonneg _) (sq_nonneg _)
  · rw [Set.indicator_of_notMem hξ,mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma sea_overlap (hf : Competitor (whole d) F)
    (h : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) η)
    {x : Wave d} (hx : ‖x‖ = 1) (hs : ∀ᵐ s ∂volume, s ∉ B → x s = 0)
    {q : Space d} {t : ℝ} (ht : 0 < t) (hp : ‖p‖ = 1)
    (hi : Integrable (spread q x) volume) (hv : (∫ ξ, spread q x ξ) ≤ t^2 * η)
    (hi' : Integrable (spinMass p x) volume) (hm : 1-η ≤ ∫ ξ, spinMass p x ξ)
    (inside : Bool) (hq : if inside then ‖q‖ + t ≤ Real.sqrt (kappaConst d)
      else Real.sqrt (kappaConst d) + t ≤ ‖q‖) :
    if inside then ‖x - U hf (A hf x)‖^2 ≤ 3*η else ‖A hf x‖^2 ≤ 3*η := by
  let D := band d (kappaConst d)
  have hD : MeasurableSet D := band_measurable _ _
  have he : seaForm p x = ∫ ξ in D, spinMass p x ξ := rfl
  have ha := local_test hf h hx hs
  rw [he] at ha
  have hn := (abs_nonneg _).trans ha
  cases inside
  · simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
    have h₁ : (∫ ξ in D, spinMass p x ξ) ≤ η := by
      apply le_of_mul_le_mul_left _ (pow_pos ht 2)
      refine (wrong_side hp ht hD hi ?_).trans hv
      intro ξ hξ
      rw [norm_sub_rev]
      exact le_trans (by linarith only [hq,(band_mem ξ).mp hξ]) (norm_sub_norm_le _ _)
    linarith only [h₁,(abs_le.mp ha).2,hn]
  · simp only [↓reduceIte] at hq ⊢
    have h₁ : (∫ ξ in Dᶜ, spinMass p x ξ) ≤ η := by
      apply le_of_mul_le_mul_left _ (pow_pos ht 2)
      refine (wrong_side hp ht hD.compl hi ?_).trans hv
      intro ξ hξ
      have h₂ := le_of_not_gt (mt (band_mem ξ).mpr hξ)
      exact le_trans (by linarith only [h₂,hq]) (norm_sub_norm_le _ _)
    rw [complement_sq,hx,one_pow]
    linarith only [h₁,(abs_le.mp ha).1,hm,integral_add_compl hD hi']

end RoundDrop.SpectralWindow
