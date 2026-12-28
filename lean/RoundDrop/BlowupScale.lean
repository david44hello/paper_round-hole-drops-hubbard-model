-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupKernel

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-- Macroscopic radius average of a translated window with relative
transition width u. At u > 0 this is a concrete double integral.
Extension to u = 0 is a separate question. -/
def macroscopic (θ : RoundDrop.Cutoff) (Q : Window d) (δ : ℝ) (ν : Measure (Space d))
    (u : ℝ) (x : Space d) :=
  ∫ y, ∫ t in radii Q.s δ 1, θ.θ ((t - rad Q (x-y)) / u) ^ 2 ∂volume ∂ν

/-- The remaining smoothness input is independent of sequences,
minimizers, and physical scales. It only asks for a smooth extension
of the indicated integral from a right neighborhood of zero. -/
def Mollification (d : Dim) : Prop :=
  ∃ θ : RoundDrop.Cutoff, ∀ Q : Window d, 0 < Q.s → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
    ∃ (ν : Measure (Space d)) (H : ℝ × Space d → ℝ),
      IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, SmallShift Q δ y) ∧
      ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, macroscopic θ Q δ ν u x = H (u,x)

private lemma radius_scale {L : ℝ} (hL : 0 < L) (s δ : ℝ) (f : ℝ → ℝ) :
    (∫ t in radii s δ L, f (t / L)) = L * ∫ r in radii s δ 1, f r := by
  have hm (t : ℝ) : t ∈ radii s δ L ↔ t/L ∈ radii s δ 1 := by
    simp only [radii,start,stop,Set.mem_Ioo,mul_one,lt_div_iff₀ hL,div_lt_iff₀ hL]
  rw [← integral_indicator (show MeasurableSet (radii s δ L) from measurableSet_Ioo),
    ← integral_indicator (show MeasurableSet (radii s δ 1) from measurableSet_Ioo),
    ← smul_eq_mul]
  have he := Measure.integral_comp_div ((radii s δ 1).indicator f) L
  rw [abs_of_pos hL] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ radii s δ L
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hm t).mp h)]
  rw [Set.indicator_of_notMem h, Set.indicator_of_notMem ((hm t).not.mp h)]

theorem scaled_rad {j : ℕ} (hj : 1 ≤ j) (Q : Window d) (z x y : Space d) :
    rad (moved Q j z y) x = stretch d j * rad Q (scaledPoint j z x - y) := by
  have hL := stretch_pos d hj
  unfold rad
  rw [Real.mul_iSup_of_nonneg hL.le]
  congr 1
  funext i
  have he : Q.coord (scaledPoint j z x - y) = Q.coord (scaledPoint j z x) - Q.U.symm y := by
    rw [Window.coord,Window.coord,← map_sub,sub_right_comm]
  change |(resize (moved Q j z y) 0).coord x i| = _
  rw [moved_coord hj,abs_mul,abs_of_pos hL,he,PiLp.sub_apply]

/-- Exact scaling of the mean. The double integral now concerns one
fixed macroscopic window, and depends on j only through w/L and the
point at which it is evaluated. -/
theorem scale_mean {j : ℕ} (hj : 1 ≤ j) (θ : RoundDrop.Cutoff) (Q : Window d)
    (δ w : ℝ) (ν : Measure (Space d)) [IsProbabilityMeasure ν] (z x : Space d) :
    meanCut θ Q j z δ w ν x = stretch d j *
      macroscopic θ Q δ ν (w * (stretch d j)⁻¹) (scaledPoint j z x) := by
  let J := radii Q.s δ (stretch d j)
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
    isFiniteMeasure_restrict.mpr (by unfold J radii; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hi : Integrable (fun q => squared θ Q j z w q x) (ν.prod (volume.restrict J)) := by
    have hc := (squared_continuous θ Q j z w).comp
      (show Continuous (fun q : Space d × ℝ => (q,x)) from continuous_id.prodMk continuous_const)
    have he (q : Space d × ℝ) : ‖squared θ Q j z w q x‖ ≤ 1 :=
      squared_bound (θ := θ) (Q := Q) (j := j) (b := z) (w := w) q x
    exact (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ he)
  have hL := stretch_pos d hj
  unfold meanCut macroscopic
  rw [integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let f (t : ℝ) := θ.θ ((t - rad Q (scaledPoint j z x - y)) / (w * (stretch d j)⁻¹)) ^ 2
  apply Eq.trans _ (radius_scale hL Q.s δ f)
  apply integral_congr_ae
  filter_upwards with t
  change θ.θ ((t - rad (moved Q j z y) x) / w)^2 = f (t / stretch d j)
  unfold f
  rw [scaled_rad hj]
  congr 2
  by_cases hw : w = 0
  · simp [hw]
  field_simp

theorem kernel_of_mollification (h : Mollification d) : KernelIdentity d := by
  obtain ⟨θ,hθ⟩ := h
  refine ⟨θ,?_⟩
  intro Q hs δ hδ hd
  obtain ⟨ν,H,hν,hy,hh,hc,hg⟩ := hθ Q hs δ hδ hd
  refine ⟨ν,H,hν,hy,hh,hc,?_⟩
  intro w hw
  have hw' := zero_lt_one.trans_le hw
  have ht : Tendsto (fun j => w * (stretch d j)⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp (stretch_large d)).const_mul w
    filter_upwards [eventually_ge_atTop 1] with j hj
    exact mul_pos hw' (inv_pos.mpr (stretch_pos d hj))
  filter_upwards [ht.eventually hg, eventually_ge_atTop 1] with j h hj
  intro z x
  rw [scale_mean hj, h]

/-- Sharp lower bound starting with the joining and completion inputs,
the geometric mollification identity and two local BV theorems. -/
theorem lower_of_mollification {c C : ℝ} (hb : Size.Bounds d c C) (hsize : SizeResult d)
    (hσ : 0 ≤ sigma d) (hx : ExcessBound d) (hj : Joining d) (hcb : CompletedBound d)
    (hex : Extraction d) (hm : Mollification d)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Tangent p x) : Lower d :=
  lower_of_kernel hb hsize hσ hx (cube_of_joining hj hcb) hex (kernel_of_mollification hm) hp htan

end RoundDrop.Blowup
