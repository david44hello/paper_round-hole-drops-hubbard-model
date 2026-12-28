-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupAverage

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable {N : ℕ → ℕ} {F : ∀ i, Tuple d (N i)} {b : ℕ → Space d}
  {p : LimitData d} {θ : RoundDrop.Cutoff} {C₀ M : ℝ}

def tested {j : ℕ} (G : Tuple d j) (z : Space d) (f : Space d → ℝ) :=
  (pureState G).localEnergy (fun x => f (scaledPoint j z x)) / surfaceScale d j

/-- Open comparison in Step 2. Integrate in physical radii. It suffices
to find one small translation with at most the smoothed average cost.
The same smooth test must work for every width. The constant K may
depend on this fixed macroscopic cube and smoothing parameter.

This concerns localization and smoothing only. It involves no choice
of exterior, surface tension, limit measures or lower estimate. -/
def AverageComparison (θ : RoundDrop.Cutoff) (N : ℕ → ℕ)
    (F : ∀ i, Tuple d (N i)) (b : ℕ → Space d) : Prop :=
  ∀ Q : Window d, 0 < Q.s → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
    ∃ (f : Space d → ℝ) (K : ℝ), Plateau Q f ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ w : ℝ, 1 ≤ w → ∀ᶠ i in atTop, ∃ y : Space d, SmallShift Q δ y ∧
        let h := sampled (pureState (F i)) θ (moved Q (N i) (b i) y) w
        let J := radii Q.s δ (stretch d (N i))
        IntegrableOn h J volume ∧ (∫ t in J, h t) ≤
          δ*Q.s*stretch d (N i) * ((tested (F i) (b i) f + K/w) * surfaceScale d (N i))

private lemma absorb_drift (d : Dim) (e : Exterior) {C δ s : ℝ} (hC : 0 < C)
    (hδ : 0 < δ) (hs : 0 < s) {V A : ℝ} (hv : 0 ≤ V)
    (h : gain d e 0 δ s ≤ A + C * (4/(δ*s) * (V + drift d e δ s))) :
    gain d e (32*C) δ s - 32*C/(δ*s) * V ≤ A := by
  have hpos : 0 ≤ C * V / (δ*s) := by positivity
  by_cases he : e = .half
  · have hcancel : C * (4/(δ*s) * drift d e δ s) =
        32*C*δ*s^(d.toNat-1) := by
      rw [drift, ite_eq_left he]
      have hp : s ^ d.toNat = s^(d.toNat-1) * s := by
        rw [← pow_succ, show d.toNat-1+1 = d.toNat by cases d <;> decide]
      rw [hp]
      field_simp
      norm_num
    simp only [gain, ite_eq_left he, faceRate, zero_mul, sub_zero] at h ⊢
    simp only [div_eq_mul_inv] at h hpos hcancel ⊢
    linarith only [h,hcancel,hpos]
  · simp only [gain, drift, ite_eq_right he, add_zero] at h ⊢
    simp only [div_eq_mul_inv] at h hpos ⊢
    linarith only [h,hpos]

private lemma large_start {s δ : ℝ} (hs : 0 < s) (hd : δ ≤ 1/8)
    (ht : Tendsto N atTop atTop) :
    Tendsto (fun i => start s δ (stretch d (N i))) atTop atTop :=
  ((stretch_large d).comp ht).const_mul_atTop (mul_pos (by linarith : 0 < 1-2*δ) hs)

/-- End of Step 2. First take the limit in the sequence of minimizers
at each fixed w, then let w tend to infinity. In particular, none of
the width-dependent constants of the joining lemma need uniform bounds. -/
theorem cubes_of_comparison (hσ : 0 ≤ sigma d) (hcell : CubeBound d)
    (ht : Tendsto N atTop atTop) (hn : ∀ i, 1 ≤ N i)
    (hc : p.Convergence N F b (fun i => pureState (F i)))
    (h₀ : 0 < C₀) (hreg : ∀ i, Controlled (pureState (F i)) C₀)
    (hi : ∀ i, Integrable (pureState (F i)).defects volume ∧
      (∀ᵐ x ∂volume, 0 ≤ (pureState (F i)).defects x))
    (hm : ∀ i, (pureState (F i)).defect Set.univ ≤ M * surfaceScale d (N i))
    (ha : AverageComparison θ N F b) : Cubes p := by
  obtain ⟨C,hC,hw⟩ := hcell θ C₀ h₀
  refine ⟨32*C,by positivity,?_⟩
  intro Q hs δ hδ hd e
  obtain ⟨f,K,hf,hf',hcompact,hav⟩ := ha Q hs δ hδ hd
  refine ⟨f,hf,?_⟩
  let V := errorVol p Q e + drift d e δ Q.s
  let P (i : ℕ) := symmDiff (scaledPhase (F i) (b i)) p.E
  have hvol : Tendsto (fun i => volume.real (P i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def, P] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hc.1
  have hloc : Tendsto (fun i => tested (F i) (b i) f) atTop (𝓝 (p.action f)) :=
    hc.2.2.2.2 f hf' hcompact
  have hfixed (w : ℝ) (hw' : 1 ≤ w) :
      gain d e 0 δ Q.s ≤ p.action f + K/w +
        C * (Q.s^(d.toNat-1)/w + 4/(δ*Q.s) * V) := by
    obtain ⟨B,r,s₀,hB,hr,_,hbound⟩ := hw w hw'
    have hl := (large_start (d := d) hs hd ht).eventually (eventually_ge_atTop s₀)
    let D := B*(4*w+4*r)*M/(δ*Q.s)
    have hsmall : Tendsto (fun i => D/stretch d (N i)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((stretch_large d).comp ht)
    have hlim := (hloc.add_const (K/w)).add
      ((((hvol.add_const (errorVol p Q e)).add_const (drift d e δ Q.s)).const_mul
        (4/(δ*Q.s)) |>.const_add (Q.s^(d.toNat-1)/w)).add hsmall |>.const_mul C)
    rw [zero_add, add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [hl, hav w hw', hc.1.eventually_lt_const ENNReal.zero_lt_top]
      with i hlow hav' hP
    obtain ⟨y,hy,hfi,hfa⟩ := hav'
    apply radius_average hσ p Q e θ (hn i) (lt_of_lt_of_le zero_lt_one hw') hs hδ hd
      hC hB hr hy hP.ne (hi i).1 (hi i).2 (hm i) _ hfi hfa
    intro t hmem
    exact hbound _ e _ (hlow.trans hmem.1.le) (hreg i)
  have hK : Tendsto (fun w : ℝ => K/w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hQ : Tendsto (fun w : ℝ => Q.s^(d.toNat-1)/w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim := (hK.const_add (p.action f)).add
    ((hQ.add_const (4/(δ*Q.s) * V)).const_mul C)
  rw [add_zero, zero_add] at hlim
  apply absorb_drift d e hC hδ hs measureReal_nonneg
  exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hfixed)

end RoundDrop.Blowup
