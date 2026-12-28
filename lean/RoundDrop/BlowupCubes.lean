-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupMeasure
public import RoundDrop.Join

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

abbrev Axes (d : Dim) := Space d ≃ₗᵢ[ℝ] Space d

def box (Q : Window d) := {y | ∀ i, |Q.coord y i| < Q.s}

def errorVol (p : LimitData d) (Q : Window d) (e : Exterior) :=
  volume.real (box Q ∩ symmDiff p.E (Q.target e))

def faceRate (d : Dim) (C δ : ℝ) : ℝ :=
  sigma d * (2 * (1 - 2 * δ)) ^ (d.toNat - 1) - C * δ

/-- The first term in (cubes) after pulling out the power of s. -/
def gain (d : Dim) (e : Exterior) (C δ s : ℝ) : ℝ :=
  if e = .half then faceRate d C δ * s ^ (d.toNat - 1) else 0

structure Plateau (Q : Window d) (f : Space d → ℝ) : Prop extends Test f where
  one : ∀ y, (∀ i, |Q.coord y i| ≤ Q.s / 2) → f y = 1
  off : ∀ y ∉ box Q, f y = 0

lemma box_meas (Q : Window d) : MeasurableSet (box Q) := by
  simp only [box, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply measurableSet_lt _ measurable_const
  unfold Window.coord
  fun_prop

lemma box_outer (Q : Window d) (hs : 0 < Q.s) :
    box Q ⊆ outer Q.z Q.s := by
  intro y hy
  rw [outer, mem_closedBall, dist_eq_norm, ← Q.U.symm.norm_map (y - Q.z)]
  change ‖Q.coord y‖ ≤ 4 * Q.s
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d.toNat, Q.s^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy i).le _
    _ = (d.toNat : ℝ) * Q.s^2 := by simp
    _ ≤ (4*Q.s)^2 := by
      have hd : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
      nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg Q.s)]

lemma Plateau.fits {Q : Window d} {f : Space d → ℝ} (h : Plateau Q f) (hs : 0 < Q.s) :
    Fits Q.z Q.s f := by
  refine ⟨h.toTest, ?_, fun y hy => h.off y (mt (@box_outer d Q hs y) hy)⟩
  intro y hy
  apply h.one
  intro i
  have hm := PiLp.norm_apply_le (Q.coord y) i
  rw [Real.norm_eq_abs] at hm
  apply hm.trans
  rw [Window.coord, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
  exact hy

/-- The precise limit estimate at the end of Step 2. Only the plateau and
support properties of the test are retained. C is independent of δ. -/
def Cubes (p : LimitData d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q : Window d, 0 < Q.s → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
    ∀ e : Exterior, ∃ f, Plateau Q f ∧
      gain d e C δ Q.s - C / (δ * Q.s) * errorVol p Q e ≤ p.action f

/-- Geometric input at ordinary cubes. This is the BV Poincaré estimate
for the indicator, with the better of the two constant phases. -/
def CubePoincare (p : LimitData d) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ Q : Window d, 0 < Q.s →
    ∃ e : Exterior, e ≠ .half ∧ errorVol p Q e ≤ K * Q.s * p.β.real (box Q)

/-- Geometric input at perimeter points. The two conclusions of De Giorgi
used here are tangent half-spaces and their cubical perimeter densities. -/
def Tangent (p : LimitData d) (x : Space d) : Prop :=
  ∃ U : Axes d,
    Tendsto (fun s => errorVol p ⟨x,U,s⟩ .half / s ^ d.toNat) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => p.β.real (box ⟨x,U,s⟩) / s ^ (d.toNat - 1))
      (𝓝[>] 0) (𝓝 (2 ^ (d.toNat - 1)))

/-- At positive perimeter density the sharp coefficient follows by first
fixing δ sufficiently small and only then shrinking the window. -/
private lemma choose_width (d : Dim) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧
      (sigma d - ε) * 2^(d.toNat-1) < faceRate d C δ := by
  have he : (sigma d - ε) * 2^(d.toNat-1) < faceRate d C 0 := by
    simp only [faceRate, mul_zero, sub_zero, mul_one]
    exact mul_lt_mul_of_pos_right (sub_lt_self _ hε) (by positivity)
  have ht : Continuous (faceRate d C) := by unfold faceRate; fun_prop
  have hv := (ht.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.eventually_const_lt he
  obtain ⟨δ, hδ, h⟩ := (hv.and (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8))).exists
  exact ⟨δ,h.1,h.2,hδ⟩

variable {p : LimitData d} {C : ℝ} {x : Space d}

/-- Compare each oriented cube with the half space selected by the
tangent, retaining the whole ε in units of the cube's perimeter mass. -/
lemma Tangent.lower (ht : Tangent p x) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (U : Axes d) (δ : ℝ), 0 < δ ∧ δ ≤ 1/8 ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (sigma d - ε) * p.β.real (box ⟨x,U,s⟩) ≤
      gain d .half C δ s - C / (δ * s) * errorVol p ⟨x,U,s⟩ .half := by
  obtain ⟨U,hv,hb⟩ := ht
  obtain ⟨δ,hδ,hsmall,hrate⟩ := choose_width d C he
  refine ⟨U,δ,hδ,hsmall,?_⟩
  have hi : (sigma d - ε) * 2^(d.toNat-1) + C/δ * 0 < faceRate d C δ := by simpa using hrate
  have ht' := ((hb.const_mul (sigma d - ε)).add (hv.const_mul (C/δ))).eventually_lt_const hi
  filter_upwards [ht', self_mem_nhdsWithin] with s h hs
  have hsp : 0 < s := hs
  have hn : d.toNat - 1 + 1 = d.toNat := by cases d <;> decide
  let v := errorVol p ⟨x,U,s⟩ .half
  have hcancel : C/δ * (v / s ^ d.toNat) =
      C / (δ*s) * v / s^(d.toNat-1) := by
    rw [← hn, pow_succ, show d.toNat - 1 + 1 - 1 = d.toNat - 1 by omega]
    field_simp
  change (sigma d - ε) * (_ / s ^ (d.toNat - 1)) + C/δ * (v / s ^ d.toNat) < _ at h
  rw [hcancel, ← mul_div_assoc, ← add_div, div_lt_iff₀ (pow_pos hsp _)] at h
  exact le_sub_iff_add_le.mpr h.le

/-- At zero perimeter density use the better pure phase and δ = 1/8.
No classification of points of the measure-theoretic boundary is needed. -/
lemma bulk_error {K s : ℝ} (hC : 0 < C) (hs : 0 < s)
    {V b : ℝ} (hv : V ≤ K * s * b) :
    C / (1/8 * s) * V ≤ 8*C*K * b := by
  calc
    _ ≤ C / (1/8 * s) * (K * s * b) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by field_simp

variable [IsFiniteMeasure p.μ₁] [IsFiniteMeasure p.μ₂] [IsFiniteMeasure p.β]

lemma outer_beta (Q : Window d) (hs : 0 < Q.s) :
    p.β.real (box Q) ≤ (ref p).real (outer Q.z Q.s) := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (measure_mono (box_outer Q hs)).trans (beta_le p _)

/-- The signed sharp perimeter domination, from the all-cubes estimate
and two purely geometric inputs. We differentiate the residual directly
so both signs, including any singular part, are treated simultaneously. -/
theorem dominates_of_cubes (hσ : 0 ≤ sigma d) (hc : Cubes p)
    (hp : CubePoincare p) (ht : ∀ᵐ x ∂p.β, Tangent p x) : p.Dominates := by
  obtain ⟨C,hC,hcost⟩ := hc
  obtain ⟨K,hK,hvol⟩ := hp
  apply dominates_of_windows p
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (ref p) ht,
    ratio_limit p.β (ref p), outer_pos (ref p)] with x hx hr hpos
  intro ε he
  by_cases hz : p.β.rnDeriv (ref p) x = 0
  · rw [hz, ENNReal.toReal_zero] at hr
    have hl := hr.const_mul (sigma d + 8*C*K)
    rw [mul_zero] at hl
    filter_upwards [hl.eventually_lt_const he, hpos, self_mem_nhdsWithin] with s hl' hs hs'
    let Q : Window d := ⟨x, LinearIsometryEquiv.refl ℝ _, s⟩
    have hq : 0 < Q.s := hs'
    obtain ⟨e,he',hv⟩ := hvol Q hq
    obtain ⟨f,hf,h⟩ := hcost Q hq (1/8) (by norm_num) le_rfl e
    refine ⟨f, hf.fits hq, ?_⟩
    rw [gain, ite_eq_right he'] at h
    have ht' : p.β.real (box Q) ≤ p.β.real (outer x s) := measureReal_mono (box_outer Q hq)
    have hsmall : (sigma d + 8*C*K) * p.β.real (box Q) ≤ ε * (ref p).real (outer x s) := by
      rw [← mul_div_assoc, div_lt_iff₀ hs] at hl'
      exact (mul_le_mul_of_nonneg_left ht' (by positivity)).trans hl'.le
    have hβ := mul_le_mul_of_nonneg_left
      (hf.toTest.integral_le (μ := p.β) (box_meas Q) hf.off) hσ
    linarith only [hβ, hsmall, h, bulk_error hC hq hv]
  · obtain ⟨U,δ,hδ,hw,hl⟩ := (hx hz).lower C he
    filter_upwards [self_mem_nhdsWithin, hl] with s hs h
    let Q : Window d := ⟨x,U,s⟩
    have hq : 0 < Q.s := hs
    obtain ⟨f,hf,hf'⟩ := hcost Q hq δ hδ hw .half
    refine ⟨f, hf.fits hq, le_trans ?_ (h.trans hf')⟩
    rw [sub_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (hf.toTest.integral_le (box_meas Q) hf.off) hσ)
      (mul_le_mul_of_nonneg_left (outer_beta (p := p) Q hq) he.le)

end RoundDrop.Blowup
