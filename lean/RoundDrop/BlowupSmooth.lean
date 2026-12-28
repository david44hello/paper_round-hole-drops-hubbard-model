-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Blowup
public import RoundDrop.BlowupMean
public import RoundDrop.BlowupRemainder

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable {c C : ℝ} {N : ℕ → ℕ} {F : ∀ i, Tuple d (N i)} {b : ℕ → Space d} {R : ℝ}

/-- A geometric input for the mean of the cutoffs. This statement
contains no states, defects or energies. The meanCut is integrated in
physical radii, without dividing by the length of the interval. Thus the
leading coefficient is δs times the spatial scale. The fixed correction
ψ accounts for the inward displacement of the cutoff at fixed width w.
Only uniform smallness of the remainder and its first derivatives in
physical coordinates is needed. -/
def ProfileExpansion (d : Dim) : Prop :=
  ∃ θ : RoundDrop.Cutoff, ∀ Q : Window d, 0 < Q.s → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
    ∃ (ν : Measure (Space d)) (f : Space d → ℝ),
      IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, SmallShift Q δ y) ∧
      Plateau Q f ∧ Smooth f ∧
      ∀ w : ℝ, 1 ≤ w → ∃ ψ : Space d → ℝ, Smooth ψ ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z : Space d,
          ∃ g : Space d → ℝ, Smooth g ∧ (∀ x, |g x| ≤ ε ∧ ∀ a, |dAxis a g x| ≤ ε) ∧
            meanCut θ Q j z δ w ν = fun x =>
              δ*Q.s*stretch d j * f (scaledPoint j z x) + ψ (scaledPoint j z x) + g x

/-- Extraction applied to further subsequences suffices to discard the
fixed correction term. No assertion for varying test functions enters. -/
theorem correction_vanishes (hex : Extraction d) (ht : Tendsto N atTop atTop)
    (hn : ∀ i, 1 ≤ N i) (hf : ∀ i, Minimizes (whole d) (F i))
    (hR : 0 < R) (hconf : ∀ i, Confined (F i) (b i) R)
    {ψ : Space d → ℝ} (hψ : Smooth ψ) :
    Tendsto (fun i => tested (F i) (b i) ψ / stretch d (N i)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨m,p,hm,_,_,hc⟩ := hex (N ∘ k) (fun i => F (k i)) (b ∘ k) R (ht.comp hk)
    (fun i => hn (k i)) (fun i => hf (k i)) hR (fun i => hconf (k i))
  refine ⟨m,?_⟩
  exact (hc.2.2.2.2 ψ hψ.1 hψ.2).div_atTop
    ((stretch_large d).comp ((ht.comp hk).comp hm.tendsto_atTop))

private lemma combine {L S s δ w D A E H T : ℝ}
    (hs : 0 < s) (hd : 0 < δ) (hw : 0 < w) (hL : 0 < L) (hS : 0 < S)
    (he : E ≤ 1/w * (A * (L*S))) (hh : H/S/L < 1/w) :
    δ*s*L*T + H + E + (D/w)*(L*S) ≤
      δ*s*L*((T/S + ((1+A+D)/(δ*s))/w)*S) := by
  have hh' := (div_lt_iff₀ hS).mp ((div_lt_iff₀ hL).mp hh)
  calc
    _ ≤ δ*s*L*T + (1/w * L)*S + 1/w * (A * (L*S)) + D/w*(L*S) := by gcongr
    _ = _ := by field_simp; ring

theorem smoothing_of_expansion (hb : Size.Bounds d c C) (hex : Extraction d)
    (hgeom : ProfileExpansion d) : Smoothing d := by
  obtain ⟨θ,hθ⟩ := hgeom
  obtain ⟨K,hK⟩ := cutoff_lip θ
  intro N F b R ht hn hf hR hconf
  refine ⟨θ,?_⟩
  intro Q hs δ hd hδ
  obtain ⟨ν,f,hν,hy,hplateau,hsmooth,havg⟩ := hθ Q hs δ hd hδ
  let D := 4*d.toNat*(K:ℝ)^2
  refine ⟨f,(1+totalFactor d C+D)/(δ*Q.s),hplateau,hsmooth.1,hsmooth.2,?_⟩
  intro w hw
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have he : 0 < 1/w := by positivity
  obtain ⟨ψ,hψ,hg⟩ := havg w hw
  have hh := correction_vanishes hex ht hn hf hR hconf hψ
  filter_upwards [ht.eventually (hg _ he), hh.eventually_lt_const he] with i hi hc
  obtain ⟨g,hg',hsmall,heq⟩ := hi (b i)
  obtain ⟨y,hys,hint,hprice⟩ := pick_shift hy hK hw' (hn i) (hf i) (b i)
  refine ⟨y,hys,hint,hprice.trans ?_⟩
  rw [heq, test_split (hf i).1 (δ*Q.s*stretch d (N i))
    (hsmooth.pull (hn i) (b i)) (hψ.pull (hn i) (b i)) hg']
  have hu := (le_abs_self _).trans (remainder_bound hb (hn i) (hf i) he hsmall)
  have hmass : (N i:ℝ) = stretch d (N i) * surfaceScale d (N i) := by
    rw [← stretch_power, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide)]
    exact (scale_pow (Nat.cast_nonneg _) d).symm
  rw [hmass] at hu ⊢
  exact combine hs hd hw' (stretch_pos d (hn i)) (scale_pos d (hn i)) hu hc

/-- The analytic averaging hypothesis can be replaced entirely by the
geometric expansion. The remaining geometric inputs are stated separately
so they may be supplied independently. -/
theorem lower_of_expansion (hb : Size.Bounds d c C) (hsize : SizeResult d)
    (hσ : 0 ≤ sigma d) (hx : ExcessBound d) (hcell : CubeBound d)
    (hex : Extraction d) (hgeom : ProfileExpansion d)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Tangent p x) : Lower d :=
  lower_of_cube hb hsize hσ hx hcell hex (smoothing_of_expansion hb hex hgeom) hp htan

end RoundDrop.Blowup
