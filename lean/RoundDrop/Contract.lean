-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Frames
public import OptimalBalls.Plancherel

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open SpinFrame HubbardRegion.Pieces
open scoped FourierTransform
namespace Texture
variable {d : Dim} {p : Patches d}

def channel (p : Patches d) (v : Space d → Spinor) (i : ℕ) (x : Space d) :=
  (p.θ i x : ℂ) * ⟪chosen p i x,v x⟫_ℂ

lemma chosen_meas (h : Valid p) (i : ℕ) :
    AEStronglyMeasurable (chosen p i) volume := by
  obtain ⟨K,hK⟩ := h.regular
  have hm : MeasurableSet (patch p i) :=
    h.domain.measurableSet.inter (isClosed_tsupport _).measurableSet
  exact ((aemeasurable_indicator_iff hm).mpr
    (((partitionSpinor_lipschitzOnWith h.partitionData hK i).continuousOn.aestronglyMeasurable
      hm).aemeasurable)).aestronglyMeasurable

lemma channel_meas (h : Valid p) {v : Space d → Spinor} (hv : Continuous v) (i : ℕ) :
    AEStronglyMeasurable (channel p v i) volume := by
  obtain ⟨_,hl⟩ := h.lip i
  exact (Complex.continuous_ofReal.comp hl.continuous).aestronglyMeasurable.mul
    ((chosen_meas h i).inner hv.aestronglyMeasurable)

lemma channels_sum (h : Valid p) (v : Space d → Spinor) (x : Space d) :
    HasSum (fun i => ‖channel p v i x‖^2)
      (p.D.indicator (fun y => ‖pauliProject (p.n y) (v y)‖^2) x) := by
  have hs : Summable (fun i => ‖channel p v i x‖^2) := by
    by_cases hx : x ∈ p.D
    · obtain ⟨U,hU,I,hi⟩ := h.finite x hx
      refine summable_of_ne_finset_zero (s := I) ?_
      intro i hix
      simp [channel, hi x (mem_of_mem_nhds hU) i hix]
    · have he : ∀ i, chosen p i x = 0 := fun i => (chosen_aligned h i).2.1 x (fun hi => hx hi.1)
      simp [channel,he]
  apply hs.hasSum_iff.mpr
  refine Eq.trans ?_ (tsum_partitionSpinor_quadForm h.partitionData x (v x))
  refine tsum_congr fun i => ?_
  by_cases hi : x ∈ patch p i
  · simp [channel, chosen_eq hi, Valid.partitionData, norm_mul, mul_pow, Real.norm_eq_abs]
  by_cases hx : x ∈ p.D
  · have ht : p.θ i x = 0 := by
      by_contra hn
      exact hi ⟨hx, subset_closure (show x ∈ Function.support (p.θ i) from hn)⟩
    simp [channel, ht, Valid.partitionData]
  simp [channel, chosen, hi, Valid.partitionData, partitionSpinor, hx]

lemma channels_le (h : Valid p) (v : Space d → Spinor) (x : Space d) :
    p.D.indicator (fun y => ‖pauliProject (p.n y) (v y)‖^2) x ≤ ‖v x‖^2 := by
  by_cases hx : x ∈ p.D
  · rw [Set.indicator_of_mem hx]
    exact le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) (pauli_contract _ (h.unit x hx) _)
  rw [Set.indicator_of_notMem hx]
  exact sq_nonneg _

theorem channel_le (h : Valid p) (v : Space d → Spinor) (i : ℕ) (x : Space d) :
    ‖channel p v i x‖ ≤ ‖v x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hs := channels_sum h v x
  exact ((hs.summable.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq).trans
    (channels_le h v x)

theorem channel_domination (h : Valid p) (v : Space d → Spinor) (hv : Continuous v)
    (hc : HasCompactSupport v) (i : ℕ) :
    term p (chosen p) v i ≤ ∫ x, ‖channel p v i x‖^2 := by
  have hi := (hv.integrable_of_hasCompactSupport hc).mono (channel_meas h hv i)
    (Eventually.of_forall (channel_le h v i))
  have hm : MemLp v 2 volume := hv.memLp_of_hasCompactSupport hc
  have hm' := hm.mono (channel_meas h hv i) (Eventually.of_forall (channel_le h v i))
  obtain ⟨hLp, he⟩ := OptimalBalls.plancherel hi hm'
  exact le_trans (setIntegral_le_integral (hLp.integrable_norm_pow (p := 2) (by decide))
    (Eventually.of_forall fun _ => sq_nonneg _)) he.le

theorem chosen_contractive (h : Valid p) : Contractive p (chosen p) := by
  intro v hv hc
  let W (i : ℕ) (x : Space d) := ‖channel p v i x‖^2
  let F (x : Space d) := ∑' i, W i x
  have hm : MemLp v 2 volume := hv.memLp_of_hasCompactSupport hc
  have hi (i) : Integrable (W i) volume :=
    (hm.mono (channel_meas h hv i) (Eventually.of_forall (channel_le h v i))).integrable_norm_pow
      (p := 2) (by decide)
  have hF : F = p.D.indicator (fun y => ‖pauliProject (p.n y) (v y)‖^2) :=
    funext fun x => (channels_sum h v x).tsum_eq
  have hInt : Integrable F volume := by
    have hmeas : AEMeasurable F volume := AEMeasurable.tsum (fun i => (hi i).aemeasurable)
    apply (hm.integrable_norm_pow (p := 2) (by decide)).mono' hmeas.aestronglyMeasurable
    filter_upwards with x
    have hn : 0 ≤ F x := tsum_nonneg (fun i => sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn, hF]
    exact channels_le h v x
  have hbound (S : Finset ℕ) : ∑ i ∈ S, term p (chosen p) v i ≤
      ∫ x in p.D, ‖pauliProject (p.n x) (v x)‖ ^ 2 := by
    calc
      _ ≤ ∑ i ∈ S, ∫ x, W i x := Finset.sum_le_sum fun i _ => channel_domination h v hv hc i
      _ = ∫ x, ∑ i ∈ S, W i x := (integral_finsetSum _ fun i _ => hi i).symm
      _ ≤ ∫ x, F x := integral_mono (integrable_finsetSum _ fun i _ => hi i) hInt
        (fun x => (channels_sum h v x).summable.sum_le_tsum S (fun _ _ => sq_nonneg _))
      _ = _ := by rw [hF, integral_indicator h.domain.measurableSet]
  have hn : 0 ≤ term p (chosen p) v := fun _ => integral_nonneg (fun _ => sq_nonneg _)
  exact ⟨summable_of_sum_le hn hbound, tsum_nonneg hn, Real.tsum_le_of_sum_le hn hbound⟩

end Texture

end RoundDrop
