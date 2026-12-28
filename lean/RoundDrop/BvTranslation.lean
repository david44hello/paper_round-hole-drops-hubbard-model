-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationCube

@[expose] public section
noncomputable section
namespace RoundDrop.VariationCube

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Blowup

variable {d : Dim}

/-- Leave room for the closure of the support inside the prescribed open set. -/
private lemma compact_cutoff {K V : Set (Space d)} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) :
    ∃ f : Space d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Set.EqOn f (fun _ => 1) K ∧ tsupport f ⊆ V := by
  obtain ⟨L,hL,hKL,hLV⟩ := exists_compact_between hK hV hKV
  obtain ⟨f,hf,hr,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hK.isClosed hKL
  have ht : tsupport f ⊆ L := by
    rw [tsupport,hs]
    exact closure_minimal interior_subset hL.isClosed
  exact ⟨f,hf,hL.of_isClosed_subset (isClosed_tsupport f) ht,
    fun x => hr (Set.mem_range_self x),fun x hx => (h1 x).mp hx,ht.trans hLV⟩

/-- The original integral counts all of K. For x in E, the point x-z cannot
lie in K, so the translated integral costs at most the excess volume of U. -/
private lemma cutoff_loss {E K U : Set (Space d)} {z : Space d} {f : Space d → ℝ}
    (hE : MeasurableSet E) (hK : IsCompact K) (hKE : K ⊆ E) (hout : ∀ x ∈ K, x + z ∉ E)
    (hU : IsOpen U) (hfin : volume U < ⊤) (hi : Integrable f volume)
    (hr : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (h1 : Set.EqOn f (fun _ => 1) K)
    (hs : tsupport f ⊆ U) :
    volume.real K - volume.real (U \ K) ≤ ∫ x in E, f x - f (x-z) := by
  have hp := measurePreserving_sub_right (volume : Measure (Space d)) z
  have hi' : Integrable (fun x => f (x-z)) volume := hp.integrable_comp_of_integrable hi
  rw [integral_sub hi.integrableOn hi'.integrableOn]
  refine sub_le_sub ?_ ?_
  · calc
      volume.real K = ∫ x in K, f x := by
        rw [setIntegral_congr_fun hK.measurableSet h1,setIntegral_const,smul_eq_mul,mul_one]
      _ ≤ ∫ x in E, f x := setIntegral_mono_set hi.integrableOn
        (Eventually.of_forall fun x => (hr x).1) (Eventually.of_forall hKE)
  · let g := (U \ K).indicator (fun _ => (1 : ℝ))
    have hm := hU.measurableSet.diff hK.measurableSet
    have hg : Integrable g volume := (integrable_indicator_iff hm).mpr
      (integrableOn_const (measure_ne_top_of_subset Set.sdiff_subset hfin.ne))
    have hg' : Integrable (fun x => g (x-z)) volume := hp.integrable_comp_of_integrable hg
    calc
      _ ≤ ∫ x in E, g (x-z) := by
        refine setIntegral_mono_on hi'.integrableOn hg'.integrableOn hE ?_
        intro x hx
        refine Set.le_indicator_apply (fun _ => (hr (x-z)).2) (fun hn => ?_)
        have hnK : x-z ∉ K := fun hk => hout _ hk (by rwa [sub_add_cancel])
        exact (image_eq_zero_of_notMem_tsupport (fun ht => hn ⟨hs ht,hnK⟩)).le
      _ ≤ ∫ x, g (x-z) := setIntegral_le_integral hg'
        (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      _ = ∫ x, g x := integral_sub_right_eq_self g z
      _ = volume.real (U \ K) := integral_indicator_one hm

/-- A violation of the translation bound persists on a compact subset of
the crossing set. Choose the cutoff's excess volume smaller than that gap. -/
theorem translation (d : Dim) (h : Difference d) : Translation d := by
  intro E β hE hβ Q hQ z
  have ho : IsOpen (box Q) := by
    simp only [box, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (by unfold Window.coord; fun_prop)
      continuous_const
  have hz : Continuous (fun x : Space d => x + z) := continuous_id.add continuous_const
  have hm : MeasurableSet (Cross E Q z) :=
    (box_meas Q).inter (((box_meas Q).preimage hz.measurable).inter
      (hE.1.inter (hE.1.preimage hz.measurable).compl))
  have hc : volume (Cross E Q z) ≠ ⊤ := by
    refine measure_ne_top_of_subset (show Cross E Q z ⊆ E from fun _ hx => hx.2.2.1) ?_
    rw [hE.2.1]
    exact ENNReal.ofReal_ne_top
  let b := ‖z‖ * β.real (box Q)
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) measureReal_nonneg
  by_contra! hbad
  obtain ⟨K,hKC,hK,hbig⟩ := hm.exists_lt_isCompact_of_ne_top hc
    ((ENNReal.ofReal_lt_iff_lt_toReal hb hc).mpr hbad)
  have hkf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hgap : b < volume.real K := (ENNReal.ofReal_lt_iff_lt_toReal hb hkf).mp hbig
  obtain ⟨U,hKU,hU,hfin,hsmall⟩ := hK.measurableSet.exists_isOpen_sdiff_lt hkf
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hgap)).ne'
  have hcost : volume.real (U \ K) < volume.real K - b :=
    ENNReal.toReal_lt_of_lt_ofReal hsmall
  obtain ⟨f,hf,hcp,hr,h1,hs⟩ := compact_cutoff hK (hU.inter (ho.inter (ho.preimage hz)))
    (fun _ hx => ⟨hKU hx,(hKC hx).1,(hKC hx).2.1⟩)
  have hl := cutoff_loss hE.1 hK (fun _ hx => (hKC hx).2.2.1) (z := z)
    (fun _ hx => (hKC hx).2.2.2) hU hfin (hf.continuous.integrable_of_hasCompactSupport hcp)
    hr h1 (hs.trans Set.inter_subset_left)
  have hu := h E β hE hβ Q hQ z f hf hcp hr (fun _ hx => (hs hx).2)
  exact (not_lt_of_ge (hl.trans hu)) (lt_sub_comm.mp hcost)

end RoundDrop.VariationCube
