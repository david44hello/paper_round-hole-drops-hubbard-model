-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowLocalized
public import RoundDrop.WindowSeeds

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open scoped FourierTransform
open HubbardSurface.Sec1 HubbardRegion.Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j} {p : Direction} {B : Set (Space d)}
  {f u : Space d → Spinor} {g w : Fin d.toNat → Space d → Spinor} {η : ℝ}

variable {δ : ℝ}

lemma local_tolerances (d : Dim) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ 2 * Real.sqrt (3*η) ≤ min (1/2) (δ/2) ∧
      (d.toNat:ℝ) * gradError d η ≤ δ/2 := by
  have hc : ContinuousAt (fun t : ℝ => 2 * Real.sqrt (3*t)) 0 := by fun_prop
  have he : ContinuousAt (fun t : ℝ => (d.toNat:ℝ) * gradError d t) 0 := by
    unfold gradError
    fun_prop
  have ha : ∀ᶠ t : ℝ in 𝓝 0, t < δ ∧ 2 * Real.sqrt (3*t) < min (1/2) (δ/2) ∧
      (d.toNat:ℝ) * gradError d t < δ/2 := by
    refine (gt_mem_nhds hδ).and ((hc.eventually (gt_mem_nhds ?_)).and
      (he.eventually (gt_mem_nhds ?_)))
    · simpa using (lt_min (by norm_num : (0:ℝ) < 1/2) (half_pos hδ))
    · simpa [gradError] using half_pos hδ
  obtain ⟨η,hη,h₁,h₂,h₃⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ha.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,hη,h₁.le,h₂.le,h₃.le⟩

theorem localized_seed (hf : Competitor (whole d) F) (hp : ‖p‖ = 1)
    (hδ : 0 < δ) (hη : 0 < η) (h₂ : 2 * Real.sqrt (3*η) ≤ min (1/2) (δ/2))
    (h₃ : (d.toNat:ℝ) * gradError d η ≤ δ/2) (hB : MeasurableSet B) (hfin : volume B ≠ ⊤)
    (hl : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) η)
    {ψ : Space d → ℝ} (h : Seed B p η u w ψ) :
    ∃ (x : Space d → Spinor) (y : Fin d.toNat → Space d → Spinor),
      Envelope F B p δ x y ∧ (∫ s, ‖x s‖^2) = 1 ∧ Function.support x ⊆ Function.support ψ := by
  obtain ⟨f,g,hh⟩ := project_seed h hf hη hp hB hfin hl
  have ht := h.trim hh
  let m := ∫ s, ‖cut ψ f s‖^2
  let a := ∫ s, ‖pauliProject p (cut ψ f s)‖^2
  have hma : a ≤ m := integral_mono (pol_int ht p) (mass_int ht) fun s =>
    pow_le_pow_left₀ (norm_nonneg _) (proj_norm_le hp _) _
  have hm : m ≤ 1 := by
    refine le_trans ?_ hh.mass
    apply integral_mono (mass_int ht) (mass_int hh.h1)
    intro s
    change ‖ψ s • f s‖^2 ≤ ‖f s‖^2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.bound s).1]
    exact pow_le_pow_left₀ (mul_nonneg (h.bound s).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (h.bound s).2) _
  have ha : 1 - 2*Real.sqrt (3*η) ≤ a := h.trim_spin hh hp
  have hm' : 1/2 ≤ m := by linarith only [ha,hma,(le_min_iff.mp h₂).1]
  have he : (∫ s, slope (cutGrad ψ f g) s) ≤ δ/2 := by
    have hi (i) : Integrable (fun s => ‖cutGrad ψ f g i s‖^2) volume :=
      (ht.2 i).1.integrable_norm_pow (p := 2) (by decide)
    unfold slope
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine le_trans ?_ h₃
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.trim_deriv hh hp hl hη i)
  refine normalize h.inside hh.aligned ht rfl (show 0 < m by linarith only [hm']) ?_ ?_
  · change _ ≤ δ * m
    linarith only [he,mul_le_mul_of_nonneg_left hm' hδ.le]
  · change (1-δ)*m ≤ a
    linarith only [hm,ha,(le_min_iff.mp h₂).2,mul_le_mul_of_nonneg_left hm' hδ.le]

/-- Local trace convergence alone on one ball of each fixed radius. -/
def LocalSeas (d : Dim) : Prop :=
  ∀ R η : ℝ, 0 < R → 0 < η → ∀ᶠ j : ℕ in atTop, ∀ F : Tuple d j,
    Minimizes (whole d) F → ∃ y : Space d, ∃ p : Direction, ‖p‖ = 1 ∧
      LocalDistance (pureState F) (Metric.ball y R) (seaForm p) (seaGradForm p) η

theorem slow_of_local (h : LocalSeas d) : SlowEnvelopes d := by
  intro k _ δ hδ
  obtain ⟨η,hη,h₁,h₂,h₃⟩ := local_tolerances d hδ
  obtain ⟨W,hW,hseed⟩ := seeds d hη
  obtain ⟨R,hR,hx⟩ := separated d k hW
  filter_upwards [h R η hR hη] with j hj
  intro F hf
  obtain ⟨z,p,hp,hl⟩ := hj F hf
  obtain ⟨x,hs,hd⟩ := hx z
  choose u w ψ h' using fun i => hseed (x i) p hp
  have hn (i) : Seed (Metric.ball z R) p η (u i) (w i) (ψ i) :=
    { h' i with inside := (h' i).inside.trans (hs i) }
  choose f g he hN hS using fun i =>
    localized_seed hf.1 hp hδ hη h₂ h₃ measurableSet_ball measure_ball_ne_top hl (hn i)
  refine ⟨_,p,hp,?_,f,g,he,disjoint_ortho (fun i => (he i).h1.1) hN ?_⟩
  · obtain ⟨t,b,ht,hq,hq'⟩ := hl
    exact ⟨t,b,ht.trans h₁,hq,hq'⟩
  · exact fun i l hil => (hd hil).mono ((hS i).trans (h' i).inside) ((hS l).trans (h' l).inside)

theorem levelLimit_of_local_seas (h : LocalSeas d) : LevelLimit d :=
  of_envelopes (slow_of_local h)

end RoundDrop.SpectralWindow
