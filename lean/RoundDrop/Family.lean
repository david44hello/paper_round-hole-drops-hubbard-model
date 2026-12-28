-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ScaleError

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open RoundDrop.Compact Temperature
namespace LocalizationProof

variable {d : Dim} {f : Space d → ℝ} {L : ℝ}

def ErrorBound (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Space d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ u : Orbitals d, u.IsState → |formError u f| ≤ C * budget u * cost f

lemma scaled_test (hL : 0 < L) (b : Space d) (hc : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun x => f (L⁻¹ • (x-b))) ∧ HasCompactSupport (fun x => f (L⁻¹ • (x-b))) := by
  let e : Space d ≃ₜ Space d :=
    { toFun := fun x => L⁻¹ • (x-b)
      invFun := fun y => L • y + b
      left_inv := fun x => by simp [smul_inv_smul₀ hL.ne']
      right_inv := fun x => by simp [inv_smul_smul₀ hL.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨hc.comp (by fun_prop : ContDiff ℝ ∞ (fun x => L⁻¹ • (x-b))),hs.comp_homeomorph e⟩

theorem family_estimate (h : ErrorBound d) {S : Set (Space d → ℝ)} {K : Set (Space d)}
    (hk : IsCompact K)
    (hs : ∀ f ∈ S, ContDiff ℝ ∞ f ∧ tsupport f ⊆ K)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ f ∈ S, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ f ∈ S, ∀ L : ℝ, 2 ≤ L → ∀ b : Space d, ∀ u : Orbitals d, u.IsState →
      |formError u (fun x => f (L⁻¹ • (x-b)))| ≤ D * budget u * ((L^2)⁻¹ * Real.log L) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨A,hA,hdec⟩ := Decay.uniform hk hs hb (d.toNat+5)
  obtain ⟨B,hB,hw⟩ := OptimalBalls.qWeight_scaled (d := d.toNat) (by cases d <;> decide)
  let r := unitScale (kappaConst d)
  have hr : 1 ≤ r := le_max_left _ _
  have hl := Real.log_nonneg hr
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let T := 1 + Real.log r / Real.log 2
  have ht : 0 < T := by unfold T; positivity
  refine ⟨C * (B*A) * T,by positivity,fun f hf L hL b u hu => ?_⟩
  have hp : 0 < L := by linarith
  obtain ⟨hc,hs'⟩ := hs f hf
  have hcs : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport f) hs'
  obtain ⟨hc',ht'⟩ := scaled_test hp b hc hcs
  have ha : Continuous (𝓕 (Decay.extensions f)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Space d)) Real.continuous_fourierChar
      continuous_inner ((Complex.ofRealCLM.continuous.comp hc.continuous).integrable_of_hasCompactSupport
        (hcs.comp_left (map_zero Complex.ofRealCLM)))
  have hh := hw (𝓕 (Decay.extensions f)) A ha.aestronglyMeasurable
    (fun q => by simpa only [Nat.cast_add,Nat.cast_ofNat] using! hdec f hf q) (L*r)
    (hL.trans (le_mul_of_one_le_right hp.le hr))
  have hn := budget_positive hu
  refine (h _ hc' ht' u hu).trans ?_
  rw [cost_dilate hp]
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (log_bound hr hL) (mul_pos hB hA).le)) (mul_nonneg hC.le hn)).trans_eq ?_
  unfold T
  ring

theorem fixed (h : ErrorBound d) : FixedTest d := by
  intro f hf hc
  have hs : ∀ g ∈ ({f} : Set (Space d → ℝ)), ContDiff ℝ ∞ g ∧ tsupport g ⊆ tsupport f := by
    rintro _ rfl
    exact ⟨hf,Set.Subset.rfl⟩
  have hb (n : ℕ) : ∃ C : ℝ, ∀ g ∈ ({f} : Set (Space d → ℝ)),
      ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hf.continuous_iteratedFDeriv (m := n) (by simp)).norm.bddAbove_range_of_hasCompactSupport
      (hc.iteratedFDeriv n).norm
    refine ⟨C,?_⟩
    rintro _ rfl x
    exact hC ⟨x,rfl⟩
  obtain ⟨D,hD,hb⟩ := family_estimate h hc.isCompact hs hb
  exact ⟨D,hD,hb f rfl⟩

theorem localization (h : ErrorBound d) : Localization d := by
  rintro C₀ hC S ⟨⟨K,hK,_,hs⟩,hb⟩
  obtain ⟨D,hD,he⟩ := family_estimate h hK hs hb
  refine ⟨D * (C₀+C₀),by positivity,fun L hL u hu hv ht f hf => ?_⟩
  have hp : 0 < L := by linarith
  have hg := Real.log_nonneg (show 1 ≤ L by linarith)
  have hv' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (by positivity)] at hv'
  have hbu : budget u ≤ (C₀+C₀) * L^d.toNat := by
    rw [add_mul]
    exact add_le_add hv' ht
  have h' := he f hf L hL 0 u hu
  simp only [sub_zero] at h'
  refine h'.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbu hD.le) (by positivity)).trans_eq ?_)
  rw [show L^d.toNat = L^(d.toNat-2)*L^2 by
    rw [← pow_add,Nat.sub_add_cancel (show 2 ≤ d.toNat by cases d <;> decide)]]
  field_simp

end LocalizationProof

end RoundDrop
