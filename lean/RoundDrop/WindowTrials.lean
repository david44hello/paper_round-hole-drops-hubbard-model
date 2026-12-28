-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowForm
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Ortho HubbardSurface.Sec1
variable {d : Dim} {j k : ℕ} {F : Tuple d j} {e : ℕ → ℝ}

lemma jet_identity {g : Fin d.toNat → Space d → Spinor} {y : Jets d}
    (h : ∀ a, (⇑(y a).fst =ᵐ[volume] fun s => project F s (g a s)) ∧
      (⇑(y a).snd =ᵐ[volume] fun s => Real.sqrt (alpha d) • (g a s - project F s (g a s)))) :
    ∀ᵐ s ∂volume, jetDensity y s = ∑ a, (‖project F s (g a s)‖^2 +
      alpha d * ‖g a s - project F s (g a s)‖^2) := by
  filter_upwards [ae_all_iff.mpr (fun a => (h a).1.and (h a).2)] with s hs
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hs a).1,(hs a).2,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs, Real.sq_sqrt (alpha_pos d).le]

lemma occupied_trace (hf : Competitor (whole d) F) :
    (∑ i, ‖occupiedDeriv hf i‖^2) = kinetic (whole d) F := by
  rw [Direct.kinetic_eq Closure.chart_whole hf.1.1]
  have h (i : Fin j) := jet_identity (F := F) (g := F.grad i) (y := occupiedDeriv hf i)
    (derivatives_spec hf (hf.1.1 i))
  calc
    _ = ∫ s, ∑ i, jetDensity (occupiedDeriv hf i) s := by
      rw [integral_finsetSum _ (fun i _ => (jet_energy _).1)]
      exact Finset.sum_congr rfl fun i _ => (jet_energy _).2.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr h] with s hs
      exact Finset.sum_congr rfl fun i _ => hs i

lemma trial_line (hf : Competitor (whole d) F) {G : Tuple d k}
    (ha : ∀ i, ∀ᵐ s ∂volume, project F s (G.value i s) = G.value i s) :
    RankOne (whole d) G ∧ phase G ≤ᵐ[volume] phase F ∧
    (∀ᵐ s ∂volume, s ∈ phase G → project G s = project F s) := by
  suffices ∀ᵐ s ∂volume, (∃ w, LineAt G s w) ∧
      (s ∈ phase G → s ∈ phase F ∧ project G s = project F s) from
    ⟨this.mono fun _ h => h.1, this.mono fun _ h hm => (h.2 hm).1,
      this.mono fun _ h hm => (h.2 hm).2⟩
  filter_upwards [hf.1.2.2,ae_all_iff.mpr ha] with s hs ht
  by_cases hm : s ∈ phase F
  · obtain ⟨w,hw⟩ := hs
    obtain ⟨u,hu,hl⟩ := line_unit hm hw
    have hG : LineAt G s u := fun i => ⟨_, (ht i).symm.trans (projected_unit hm hu hl _)⟩
    exact ⟨⟨u,hG⟩,fun hp => ⟨hm,funext fun v =>
      (projected_unit hp hu hG v).trans (projected_unit hm hu hl v).symm⟩⟩
  · have hz (i : Fin k) : G.value i s = 0 := by
      rw [← ht i]
      simp [project,zero_off_phase F hm]
    exact ⟨⟨0,fun i => ⟨0,by simp [hz]⟩⟩, by simp [phase,density,hz]⟩

/-- Realize a finite orthonormal system as a competitor in the original
fixed line. The cost can only decrease on restricting to its new phase. -/
theorem trial (hf : Competitor (whole d) F) (he : Levels F e) (hk : 1 ≤ k)
    {u : Fin k → Wave d} {v : Fin k → Jets d} (hu : Orthonormal ℂ u)
    (hv : ∀ i, Realizes F (u i) (v i)) :
    (∑ i ∈ Finset.range k, e i) ≤ ∑ i, ‖v i‖^2 := by
  choose f g hh hx ha hy using hv
  let G : Tuple d k := ⟨f,g⟩
  obtain ⟨hr,hs,hp⟩ := trial_line (G := G) hf ha
  have hc : Competitor (whole d) G := by
    refine competitor_iff.mpr ⟨⟨hh,?_,hr⟩,ne_top_of_le_ne_top hf.2.1 (measure_mono_ae hs)⟩
    ext i l
    rw [gram,Matrix.of_apply,Matrix.one_apply,← orthonormal_iff_ite.mp hu i l,
      MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx i,hx l] with s hi hl
    rw [hi,hl]
  have ht : kinetic (whole d) G ∈ energiesOn F k := ⟨G,hc,hs,hp,rfl⟩
  refine ((he.2 k hk).1 ht).trans ?_
  have hi := integrable_finsetSum Finset.univ fun i _ => (jet_energy (v i)).1
  calc
    _ = ∫ s in phase G, ∑ i, jetDensity (v i) s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hp,ae_restrict_mem₀ (phase_nullMeasurable hc.1.1),
        ae_restrict_of_ae (ae_all_iff.mpr fun i => jet_identity (hy i))] with s h h' h''
      simp only [kineticDensity,h h',h'']
      rfl
    _ ≤ ∫ s, ∑ i, jetDensity (v i) s :=
      setIntegral_le_integral hi (Eventually.of_forall fun _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (jet_energy _).1)]
      exact Finset.sum_congr rfl fun i _ => (jet_energy _).2

lemma filled (hj : 1 ≤ j) (hf : Minimizes (whole d) F) (he : Levels F e) :
    (∑ i ∈ Finset.range j, e i) = ∑ i, ‖occupiedDeriv hf.1 i‖^2 := by
  rw [occupied_trace,← filled_levels (exchangeDensity_pos d).le (alpha_pos d).le hj hf he]
  change cost _ _ - priceVolume F = _
  rw [← hf.2]
  exact add_sub_cancel_right _ _

end RoundDrop.SpectralWindow
