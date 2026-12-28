-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsCompact
public import HubbardRegion.Size.Threshold

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

variable {C ζ : ℝ}

open Classical in
/-- Only failure inside the clustered configurations. -/
def clusteredFailure (d : Dim) (C : ℝ) (j : ℕ) (ζ : ℝ) (s : Sample) (ρ : Operators d s) :=
  ∑ S : Occupation d s, if NoDouble S ∧
    Clustered d s (spanScale d C j * s.R d / 2) (emptySites S) ∧
    ¬Good d s j ζ (emptySites S) then basisProb ρ S else 0

lemma cluster_bound (h : Projected d j s ρ) :
    clusterProbability d s (spanScale d C j * s.R d / 2) ρ ≤
      ballProbability d s j ζ ρ + clusteredFailure d C j ζ s ρ := by
  classical
  unfold clusterProbability ballProbability clusteredFailure
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases h₁ : NoDouble S
  · by_cases h₂ : Clustered d s (spanScale d C j * s.R d / 2) (emptySites S)
    · by_cases h₃ : Good d s j ζ (emptySites S) <;> simp [h₁,h₂,h₃]
    by_cases h₃ : Good d s j ζ (emptySites S) <;> simp [h₁,h₂,h₃,basisProb_nonneg h.2.1]
  simp [h₁]

/-- Open localization estimate for the expanding-torus branch. -/
def LargeCase (d : Dim) (C : ℝ) (j : ℕ) (ζ : ℝ) : Prop :=
  ∀ (t : ℕ → Sample) (σ : ∀ n, Operators d (t n)), Scaling d t atTop →
    (∀ n, Projected d j (t n) (σ n)) →
    Tendsto (fun n => scaledState d j (t n) (σ n)) atTop (𝓝 (energyAt d j)) →
    ∃ n, clusteredFailure d C j ζ (t n) (σ n) ≤ ζ/2

/-- Sufficient fixed-period estimate on individual labels. The original
side constraint is retained along the approximating sequence. -/
def BoundedCase (d : Dim) (C : ℝ) (j : ℕ) (ζ : ℝ) : Prop :=
  ∀ (l : Period), spanScale d C j ≤ l.val →
    ∀ p : Path d j l, (∀ n, spanScale d C j ≤ (p.t n).ratio d) →
      ∃ᶠ n in atTop, 1-ζ/2 ≤ p.success ζ n

/-- Reduce the exact two thresholds to the two kinds of scaling limits.
The overall size witness C is used unchanged. -/
theorem thresholds (hc : SizeConstant d C) (hj : 1 ≤ j) (hz : 0 < ζ)
    (hfin : BoundedCase d C j ζ) (hinf : LargeCase d C j ζ) :
    ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧ ProjectedDrop d C j ζ R₀ ε := by
  obtain ⟨B,δ,hB,hδ,hcl,_⟩ := hc.2.2 j hj _ (half_pos hz)
  by_contra! hbad
  have hn (n : ℕ) : ∃ (s : Sample) (ρ : Operators d s),
      (n:ℝ) ≤ s.R d ∧ spanScale d C j ≤ s.ratio d ∧ Projected d j s ρ ∧
      IsNearTJGround d s.L s.U j (tol n / s.R d ^ 2) ρ ∧
      ballProbability d s j ζ ρ < 1-ζ ∧ ζ/2 < clusteredFailure d C j ζ s ρ := by
    have hb := hbad (max B (n:ℝ)) (min δ (tol n)) (lt_max_of_lt_left hB) (lt_min hδ (tol_pos n))
    unfold ProjectedDrop at hb
    push Not at hb
    obtain ⟨s,hr,hl,hN,ρ,hρ,hfail⟩ := hb
    have hp : Projected d j s ρ := ⟨hN,hρ.1,hρ.2.1,hρ.2.2.1⟩
    have hnear (a : ℝ) (ha : min δ (tol n) ≤ a) :
        IsNearTJGround d s.L s.U j (a / s.R d ^ 2) ρ :=
      ⟨hρ.1,hρ.2.1,hρ.2.2.1,hρ.2.2.2.trans (by gcongr)⟩
    have hh := cluster_bound (C := C) (ζ := ζ) hp
    have hs := hcl s ((le_max_left _ _).trans hr) hl hN ρ (hnear _ (min_le_left _ _))
    exact ⟨s,ρ,(le_max_right _ _).trans hr,(le_div_iff₀ (s.R_pos d)).mpr hl,hp,
      hnear _ (min_le_right _ _),hfail,by linarith only [hh,hs,hfail]⟩
  choose t σ hr hl hp hσ hb hf using hn
  have ht := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => scaledState d j (t n) (σ n) - (t n).scaledY d j) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr
      (near_energy_sandwich (s := t n) (hσ n)).1) (fun n => ?_) tol_zero
    have hx := (near_energy_sandwich (s := t n) (hσ n)).2
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 ((t n).R_pos d).ne')] at hx
    exact sub_le_iff_le_add'.mpr hx
  by_cases htop : Tendsto (fun n => (t n).ratio d) atTop atTop
  · have hscale : Scaling d t atTop := ⟨ht,htop⟩
    obtain ⟨n,hn⟩ := hinf t σ hscale hp
      (Size.near_limit hj (theorem_1_1 d j hj).1.2 hscale hσ)
    exact (hf n).not_ge hn
  rw [tendsto_atTop] at htop
  push Not at htop
  obtain ⟨M,hM⟩ := htop
  obtain ⟨u,hu,hu'⟩ := extraction_of_frequently_atTop hM
  obtain ⟨a,ha,v,hv,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => (t (u n)).ratio d) (fun n => ⟨hl _,(hu' n).le⟩)
  let l : Period := ⟨a,(Size.span_pos hc.1 hj).trans_le ha.1⟩
  have hk := (hu.comp hv).tendsto_atTop
  have hscale : Scaling d (t ∘ u ∘ v) (𝓝 l.val) := ⟨ht.comp hk,hlim⟩
  have hE := (((theorem_1_1 d j hj).2 l).2 _ hscale).2
  have hlim' := (he.comp hk).add hE
  simp only [Function.comp_def,sub_add_cancel,zero_add] at hlim'
  obtain ⟨p,hdef,w,_,hw⟩ := select_path hj (σ := fun n => σ (u (v n))) hscale
    (fun _ => hp _) hlim' (fun _ => hb _)
  exact hfin l ha.1 p (by rw [hw]; exact fun _ => hl _)
    ((hdef _ (half_lt_self hz)).mono fun _ hx => hx.not_ge)

theorem projected (hc : SizeConstant d C)
    (hfin : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, BoundedCase d C j ζ)
    (hinf : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, LargeCase d C j ζ) :
    ProjectedPositionsAt d C := by
  intro ζ hz
  filter_upwards [eventually_ge_atTop 1,hfin ζ hz,hinf ζ hz] with j hj ha hb
  exact thresholds hc hj hz ha hb

end RoundDrop.Positions
