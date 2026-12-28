-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SlowProof
public import RoundDrop.Plancherel

@[expose] public section
noncomputable section
namespace RoundDrop.Texture

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open SpinFrame
variable {d : Dim} {p : Patches d} {v : Space d → Spinor}

lemma channel_mem (h : Valid p) (hv : MemLp v 2 volume) (i : ℕ) :
    MemLp (channel p v i) 2 volume := by
  obtain ⟨_,hl⟩ := h.lip i
  exact hv.mono ((Complex.continuous_ofReal.comp hl.continuous).aestronglyMeasurable.mul
    ((chosen_meas h i).inner hv.aestronglyMeasurable)) (Eventually.of_forall (channel_le h v i))

/-- The scalar Fermi projector in each channel acts on arbitrary L² input. -/
def termL2 (h : Valid p) (hv : MemLp v 2 volume) (i : ℕ) : ℝ :=
  ∫ ξ in {ξ : Space d | OptimalBalls.kin ξ < kappaConst d},
    ‖(𝓕 ((channel_mem h hv i).toLp _) : Lp ℂ 2 (volume : Measure (Space d))) ξ‖^2

lemma termL2_agrees (h : Valid p) (hv : MemLp v 2 volume) (hi : Integrable v volume)
    (i : ℕ) : termL2 h hv i = term p (chosen p) v i := by
  have hm := channel_mem h hv i
  have ha := Plancherel.forward_ae
    (hi.mono hm.aestronglyMeasurable (Eventually.of_forall (channel_le h v i))) hm
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ha] with x hx
  exact congrArg (fun z : ℂ => ‖z‖^2) hx

private lemma scalar_norm {f : Space d → ℂ} {w : Lp ℂ 2 (volume : Measure (Space d))}
    (hf : ⇑w =ᵐ[volume] f) : ‖w‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hk : (↑(‖w‖^2 : ℝ) : ℂ) = ⟪w,w⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
  rw [hk, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  simp [hx, inner_self_eq_norm_sq_to_K]

lemma termL2_bound (h : Valid p) (hv : MemLp v 2 volume) (i : ℕ) :
    termL2 h hv i ≤ ∫ x, ‖channel p v i x‖^2 := by
  let w := (channel_mem h hv i).toLp _
  have hm := (Lp.memLp (𝓕 w)).integrable_norm_pow (p := 2) (by decide)
  refine (setIntegral_le_integral hm (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
  rw [← scalar_norm (w := 𝓕 w) (by rfl),Lp.norm_fourier_eq]
  exact scalar_norm (channel_mem h hv i).coeFn_toLp

/-- The contraction in Lemma 3.1 holds as an inequality of quadratic
forms on the full L² space, with the same choice of local phases. -/
theorem slow_sea_L2 (h : Valid p) :
    Aligned p (chosen p) ∧ Energy p (chosen p) (rhoStarConst d) ∧
      ∀ (v : Space d → Spinor) (hv : MemLp v 2 volume),
        Summable (termL2 h hv) ∧ 0 ≤ ∑' i, termL2 h hv i ∧
        (∑' i, termL2 h hv i) ≤ ∫ x in p.D, ‖pauliProject (p.n x) (v x)‖^2 := by
  refine ⟨chosen_aligned h,chosen_energy h,fun v hv => ?_⟩
  let W (i : ℕ) (x : Space d) := ‖channel p v i x‖^2
  let F (x : Space d) := ∑' i, W i x
  have hi (i) : Integrable (W i) volume :=
    (channel_mem h hv i).integrable_norm_pow (p := 2) (by decide)
  have hF : F = p.D.indicator (fun y => ‖pauliProject (p.n y) (v y)‖^2) :=
    funext fun x => (channels_sum h v x).tsum_eq
  have hInt : Integrable F volume := by
    have hmeas : AEMeasurable F volume := AEMeasurable.tsum (fun i => (hi i).aemeasurable)
    apply (hv.integrable_norm_pow (p := 2) (by decide)).mono' hmeas.aestronglyMeasurable
    filter_upwards with x
    have hn : 0 ≤ F x := tsum_nonneg (fun i => sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn, hF]
    exact channels_le h v x
  have hbound (S : Finset ℕ) : ∑ i ∈ S, termL2 h hv i ≤
      ∫ x in p.D, ‖pauliProject (p.n x) (v x)‖ ^ 2 := by
    calc
      _ ≤ ∑ i ∈ S, ∫ x, W i x := Finset.sum_le_sum fun i _ => termL2_bound h hv i
      _ = ∫ x, ∑ i ∈ S, W i x := (integral_finsetSum _ fun i _ => hi i).symm
      _ ≤ ∫ x, F x := integral_mono (integrable_finsetSum _ fun i _ => hi i) hInt
        (fun x => (channels_sum h v x).summable.sum_le_tsum S (fun _ _ => sq_nonneg _))
      _ = _ := by rw [hF, integral_indicator h.domain.measurableSet]
  have hn : 0 ≤ termL2 h hv := fun _ => integral_nonneg (fun _ => sq_nonneg _)
  exact ⟨summable_of_sum_le hn hbound, tsum_nonneg hn, Real.tsum_le_of_sum_le hn hbound⟩

end RoundDrop.Texture
