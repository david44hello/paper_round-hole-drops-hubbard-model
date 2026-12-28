-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowGradient

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open scoped FourierTransform
open HubbardSurface.Sec1 HubbardRegion.Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j} {p : Direction} {B : Set (Space d)}
  {f u : Space d → Spinor} {g w : Fin d.toNat → Space d → Spinor} {η : ℝ}

/-- A test spinor in the constant sea, surrounded by a larger cutoff.
There is no constraint involving the minimizing line on these functions. -/
structure Seed (B : Set (Space d)) (p : Direction) (η : ℝ)
    (u : Space d → Spinor) (w : Fin d.toNat → Space d → Spinor) (ψ : Space d → ℝ) : Prop where
  h1 : H1 (whole d) u w
  unit : (∫ s, ‖u s‖^2) = 1
  spin : ∀ s, pauliProject p (u s) = u s
  slow : (∫ s, slope w s) ≤ kappaConst d * η
  equals : ∀ s, ψ s • u s = u s
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  bound : ∀ s, ψ s ∈ Set.Icc (0:ℝ) 1
  inside : Function.support ψ ⊆ B
  deriv : ∀ a s, (fderiv ℝ ψ s (axis (d := d) a))^2 ≤ kappaConst d * η

variable {ψ : Space d → ℝ}

lemma Seed.support (h : Seed B p η u w ψ) (s) (hs : s ∉ B) : u s = 0 := by
  rw [← h.equals s,show ψ s = 0 from Classical.byContradiction fun hn => hs (h.inside hn),zero_smul]

lemma Seed.compact_support (h : Seed B p η u w ψ) :
    ∃ R : ℝ, ∀ᵐ s ∂volume, R ≤ ‖s‖ → u s = 0 := by
  obtain ⟨R,hR⟩ := h.compact.isCompact.isBounded.subset_ball (0 : Space d)
  refine ⟨R,Eventually.of_forall fun s hs => ?_⟩
  have hn : s ∉ tsupport ψ := fun hz => by
    have ht := hR hz
    rw [Metric.mem_ball,dist_zero_right] at ht
    exact hs.not_gt ht
  rw [← h.equals s,image_eq_zero_of_notMem_tsupport hn,zero_smul]

lemma Seed.orthogonal_loss (h : Seed B p η u w ψ) (hf : Competitor (whole d) F)
    (hη : 0 < η) (hp : ‖p‖ = 1) (hB : MeasurableSet B) (hfin : volume B ≠ ⊤)
    (hl : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) η) :
    let X : Wave d := h.h1.1.toLp u
    ‖X - U hf (A hf X)‖^2 ≤ 3 * η := by
  let X : Wave d := h.h1.1.toLp u
  have hx : ⇑X =ᵐ[volume] u := h.h1.1.coeFn_toLp
  have hu : ‖X‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [wave_norm hx,h.unit,one_pow]
  have hs : ∀ᵐ s ∂volume, s ∉ B → X s = 0 :=
    hx.mono fun s he hn => he.trans (h.support s hn)
  have hfi : Integrable u volume := by
    have : IsFiniteMeasure (volume.restrict B) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    have hm : MemLp u 2 volume := h.h1.1
    exact ((integrable_indicator_iff hB).mpr
      ((hm.mono_measure Measure.restrict_le_self).integrable one_le_two)).congr
        (Eventually.of_forall fun s => by
          by_cases hs' : s ∈ B <;> simp [hs',h.support s])
  obtain ⟨R,hR⟩ := h.compact_support
  obtain ⟨hi,hv⟩ := spread_eq h.h1 hR 0
  obtain ⟨hi',hm⟩ := spin_mass_eq p h.h1.1 hfi
  have hk := Real.sqrt_pos.mpr (kappaConst_pos d)
  refine sea_overlap hf hl hu hs hk hp hi ?_ hi' ?_ true ?_
  · rw [Real.sq_sqrt (kappaConst_pos d).le]
    refine hv.trans_le ?_
    simpa [errorAt,phaseRate,slope] using h.slow
  · refine le_trans ?_ hm.symm.le
    simp_rw [h.spin,h.unit]
    linarith
  · simp

lemma synth_ae {z : Fin j → Wave d} {v : Fin j → Space d → Spinor}
    (hz : ∀ i, ⇑(z i) =ᵐ[volume] v i) (c : Coeff j) :
    ⇑(synth z c) =ᵐ[volume] fun s => ∑ i, c i • v i s := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • z i)).trans ?_
  filter_upwards [ae_all_iff.mpr hz,ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (z i)]
    with s hs ht
  simp only [ht,Pi.smul_apply,hs]

structure Projected (hf : Competitor (whole d) F) (u : Space d → Spinor) (η : ℝ)
    (f : Space d → Spinor) (g : Fin d.toNat → Space d → Spinor) : Prop where
  h1 : H1 (whole d) f g
  aligned : ∀ᵐ s ∂volume, project F s (f s) = f s
  mass : (∫ s, ‖f s‖^2) ≤ 1
  loss : (∫ s, ‖u s - f s‖^2) ≤ 3 * η
  deriv : ∃ c : Coeff j, ‖c‖ ≤ 1 ∧ ∀ a,
    ⇑(synth (gradWave hf a) c) =ᵐ[volume] g a

lemma project_seed (h : Seed B p η u w ψ) (hf : Competitor (whole d) F)
    (hη : 0 < η) (hp : ‖p‖ = 1) (hB : MeasurableSet B) (hfin : volume B ≠ ⊤)
    (hl : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) η) :
    ∃ f g, Projected hf u η f g := by
  let X : Wave d := h.h1.1.toLp u
  have hx : ⇑X =ᵐ[volume] u := h.h1.1.coeFn_toLp
  let c := A hf X
  have hc : ‖c‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    have ht := sq_nonneg ‖X - U hf (A hf X)‖
    rw [complement_sq,wave_norm hx,h.unit] at ht
    simpa only [one_pow] using (sub_nonneg.mp ht : ‖c‖^2 ≤ 1).trans_eq (one_pow 2).symm
  let f (s) := ∑ i, c i • F.value i s
  let g (a s) := ∑ i, c i • F.grad i a s
  have he : ⇑(U hf c) =ᵐ[volume] f :=
    synth_ae (z := occupied hf) (v := F.value) (fun i => (tupleL2 hf i).coeFn_toLp) c
  refine ⟨f,g,⟨h1_mix hf.1.1 c,?_,?_,?_,c,hc,fun a =>
    synth_ae (z := gradWave hf a) (v := fun i => F.grad i a) (fun i => ((hf.1.1 i).2 a).1.coeFn_toLp) c⟩⟩
  · obtain ⟨f',g',_,he',ha,_⟩ := U_realizes hf c
    filter_upwards [he,he',ha] with s hs hs' h₀
    rw [← hs,hs',h₀]
  · rw [← wave_norm he,U_norm]
    exact pow_le_one₀ (norm_nonneg _) hc
  · rw [← wave_norm (wave_diff hx he)]
    exact h.orthogonal_loss hf hη hp hB hfin hl

end RoundDrop.SpectralWindow
