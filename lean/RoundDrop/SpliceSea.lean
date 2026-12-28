-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceModes

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open Faces.Packets SpinFrame HubbardSurface.Sec1
open scoped FourierTransform

/-- A cut sea with a single spinor-valued envelope. Only the gradient
bound is needed, so the isotropic cost is kept here. -/
structure Sea (b : Space d → Spinor) (F : Frame d Coeff) : Prop where
  sobr : F.Sobolev
  density : ∀ᵐ x ∂volume, F.rho x = rhoStarConst d * ‖b x‖^2
  grad : ∀ᵐ x ∂volume, (∑ a, sq (F.D a x)) = rhoStarConst d * gradSq b x +
    (kappaConst d * rhoStarConst d - aCost d) * ‖b x‖^2
  test : ∀ v : Space d → Spinor, MemLp v 2 volume →
    ‖response F.A v‖^2 ≤ ∫ x, ‖b x‖^2 * ‖v x‖^2
  fixes : ∀ P : Space d → Line, (∀ᵐ x ∂volume, P x (b x) = b x) →
    ∀ᵐ x ∂volume, ∀ c, P x (F.A x c) = F.A x c

variable {b : Space d → Spinor} {L : NNReal} {F : Frame d Coeff}

lemma sea_test (hl : LipschitzWith L b) (hc : HasCompactSupport b)
    (hb : ∀ x, ‖b x‖ ≤ 1) {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    (∫ ξ, ‖∫ x, ⟪wave b x ξ,v x⟫_ℂ‖^2 ∂frequencies d) ≤
      ∫ x, ‖b x‖^2 * ‖v x‖^2 := by
  let f (x) := ⟪b x,v x⟫_ℂ
  have hm : MemLp b 2 volume := hl.continuous.memLp_of_hasCompactSupport hc
  have h1 : Integrable f volume := Ortho.pairing hm hv
  have h2 : MemLp f 2 volume := by
    refine hv.mono h1.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb x))
  have he (ξ : Space d) : (∫ x, ⟪wave b x ξ,v x⟫_ℂ) = 𝓕 f ξ := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    rw [wave,seaWave,inner_smul_left,frequency,real_inner_smul_left,real_inner_comm,
      starRingEnd_apply,Complex.star_def,← Complex.exp_conj]
    simp [f,mul_comm Complex.I,map_ofNat]
  have hi : Integrable (fun x => ‖b x‖^2 * ‖v x‖^2) volume := by
    refine (hv.integrable_norm_pow (p := 2) (by decide)).bdd_mul (c := 1)
      (hl.continuous.norm.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (hb x)
  obtain ⟨hm',hP⟩ := OptimalBalls.plancherel h1 h2
  simp_rw [he]
  refine (setIntegral_le_integral (s := band d (kappaConst d))
    (hm'.integrable_norm_pow (p := 2) (by decide))
    (Eventually.of_forall fun _ => sq_nonneg _)).trans (hP.trans_le ?_)
  refine integral_mono (h2.integrable_norm_pow (p := 2) (by decide)) hi (fun x => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

lemma sea_derivative (hl : LipschitzWith L b) :
    ∀ᵐ x ∂volume, (∫ ξ, ∑ a, ‖speed b a x ξ‖^2 ∂frequencies d) =
      rhoStarConst d * gradSq b x + (kappaConst d * rhoStarConst d - aCost d) * ‖b x‖^2 := by
  filter_upwards [speed_ae hl,hl.ae_differentiableAt] with x hx hd
  simp_rw [hx]
  have ha := (exchangeDensity_pos d).le
  have ht : tauStarConst d = kappaConst d * rhoStarConst d - aCost d := by
    unfold aCost
    linarith only [tauStarConst_sum_rule d ha]
  exact (integral_frequencies (fun p => gradSq (seaWave b p) x)).trans (by
    rw [integral_gradSq_seaWave _ hd,seaDensityMom_kappaConst d ha,
      seaKineticMom_kappaConst d ha,ht])

theorem sea (hl : LipschitzWith L b) (hc : HasCompactSupport b) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ∃ F : Frame d Coeff, Sea b F := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (BandSpace (frequencies d)) := inferInstance
  obtain ⟨B,_⟩ := diagonal_axes (0 : BandSpace (frequencies d) →L[ℂ] BandSpace (frequencies d))
    isCompactOperator_zero (by intro x y; simp)
  have h := wave_family hl hc
  let C := h.columns B
  refine ⟨C.frame 0,C.sobolev 0,?_,?_,?_,?_⟩
  · filter_upwards [h.rho_eq B 0] with x hx
    rw [hx]
    simp only [wave,norm_seaWave,integral_const,smul_eq_mul,freq_mass]
  · filter_upwards [h.cost_eq B 0,sea_derivative hl] with x hx he
    have ht := hx (ContinuousLinearMap.id ℂ Spinor)
    have hid (A : Row Coeff) : costSq d (ContinuousLinearMap.id ℂ Spinor) A = sq A := by
      simp [costSq,sq]
    have hid' (v : Spinor) : term d (ContinuousLinearMap.id ℂ Spinor) v = ‖v‖^2 := by
      simp [term]
    simp only [hid,hid'] at ht
    exact ht.trans he
  · intro v hv
    exact (h.response_eq B 0 hv).trans_le (sea_test hl hc hb hv)
  intro P hp
  apply C.fixes 0
  intro i
  filter_upwards [hp,slice h.val] with x hx hm
  change P x (coefficient (B.vec i) (wave b x)) = _
  rw [← coeff_map (P x) hm]
  have he : P x ∘ wave b x = wave b x := by
    funext ξ
    simp [wave,seaWave,map_smul,hx]
  rw [he]
  rfl

end RoundDrop.Splice
