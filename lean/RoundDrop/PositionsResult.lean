-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsReduction
public import RoundDrop.PositionsMesh
public import RoundDrop.PositionsFamily

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

namespace Window
open HubbardSurface.Sec1 HubbardRegion.Discrete
variable {C w : ℝ} {c y : Space d}

variable {η : ℝ}

lemma finite_counts (hj : 1 ≤ j) (hη : η ≤ 1/2) {z : Space d} {t : ℝ}
    {A B : Set (Space d)} (hA : A ⊆ mapPoint s (Trial.rate l s • y) (mesh d j s) ⁻¹'
      torusBall s z t ∩ domain d) (hB : mapPoint s (Trial.rate l s • y) (mesh d j s) ⁻¹'
      torusBall s z t ∩ domain d ⊆ B)
    (X : Finset (Sites d s)) (hX : ∀ x ∈ X, sitePoint d s x ∈
      torusBall s (Trial.rate l s • y) ((1+η)*(stretch d j * radius d * s.R d))) :
    count (sampleSet l s j y A) X ≤ numberIn d s X (torusBall s z t) ∧
    numberIn d s X (torusBall s z t) ≤ count (sampleSet l s j y B) X := by
  classical
  unfold count numberIn
  constructor <;> apply Nat.cast_le.mpr <;> apply Finset.card_le_card
  · intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨u,hu,he⟩ := mem_sample.mp hx'
    refine Finset.mem_filter.mpr ⟨hx,?_⟩
    rw [← he]
    exact (hA hu).1
  intro x hx
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_inter.mpr ⟨hx,mem_sample.mpr ?_⟩
  obtain ⟨v,hv,he⟩ := hX x hx
  let c := Trial.rate l s • y
  let w := mesh d j s
  have hw : 0 < w := mesh_pos s hj
  have hle : (1+η)*(stretch d j * radius d * s.R d) ≤ w*(2*radius d) := by
    have hb := mul_pos (mul_pos (stretch_pos d hj) (radius_pos (rhoStarConst_pos d))) (s.R_pos d)
    unfold w mesh
    linarith only [mul_le_mul_of_nonneg_right (show 1+η ≤ 2 by linarith) hb.le]
  let u := w⁻¹ • (v-c)
  have hu : u ∈ domain d := (affine_pull hw).mpr (Metric.ball_subset_ball hle hv)
  have he' : mapPoint s c w u = sitePoint d s x := by
    rw [mapPoint,show w • u + c = v by unfold u; rw [smul_inv_smul₀ hw.ne',sub_add_cancel]]
    exact he
  exact ⟨u,hB ⟨show mapPoint s c w u ∈ torusBall s z t from he'.symm ▸ hx',hu⟩,he'⟩

/-- Simultaneous comparison on every original torus ball. Uniformity of
the mesh approximation here uses only finitely many continuity sets. -/
theorem mesh_brackets (hs : ContinuumSize d C) (hr : RoundTheorem d) : MeshBrackets d C := by
  intro η hη hη'
  have hρ := rhoStarConst_pos d
  let ε := η / 2 / rhoStarConst d
  have he : 0 < ε := div_pos (half_pos hη) hρ
  obtain ⟨N,F,hF,hb⟩ := family d he
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  intro l _ t ht hside y
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hsz (n) : mesh d j (t n) * (2*radius d) ≤ (t n).L/2 := by
    have h := (le_div_iff₀ ((t n).R_pos d)).mp (hside n)
    change C * stretch d j * (t n).R d ≤ (t n).L at h
    have hm := mul_le_mul_of_nonneg_right (room hs hr)
      (mul_pos (stretch_pos d hj) ((t n).R_pos d)).le
    unfold mesh
    linarith only [hm,h]
  have hu : ∀ᶠ n in atTop, ∀ i : Fin N, |reference d l j (t n) y (sampleSet l (t n) j y (F i)) -
      rhoStarConst d * (j:ℝ) * weight d (F i)| < η/2*j := by
    refine eventually_all.mpr fun i => ?_
    have h := reference_limit hj ht hsz y (hF i).1 (hF i).2.1 (hF i).2.2
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h _ (mul_pos (half_pos hη) hj')
  filter_upwards [hu] with n hn
  let s := t n
  let c := Trial.rate l s • y
  let w := mesh d j s
  refine ⟨fun i => sampleSet l s j y (F i),⟨?_⟩⟩
  intro z t' _ _
  let A := mapPoint s c w ⁻¹' torusBall s z t'
  obtain ⟨a,b,ha,hb',hgap⟩ := hb s w (mesh_pos s hj) (hsz n) c z t'
  refine ⟨a,b,fun X _ hX => finite_counts hj hη' ha hb' X hX,?_⟩
  have hlo : weight d (F a) ≤ weight d A := (weight_mono ha).trans_eq (weight_cut A)
  have hhi : weight d A ≤ weight d (F b) := (weight_cut A).symm.trans_le (weight_mono hb')
  have h1 := mul_le_mul_of_nonneg_left (show weight d A - weight d (F a) ≤ ε from
    by linarith only [hhi,hgap]) (mul_pos hρ hj').le
  have h2 := mul_le_mul_of_nonneg_left (show weight d (F b) - weight d A ≤ ε from
    by linarith only [hlo,hgap]) (mul_pos hρ hj').le
  have heq : rhoStarConst d * (j:ℝ) * ε = η/2*j := by unfold ε; field_simp
  have he' : aim d s j c z t' = rhoStarConst d * (j:ℝ) * weight d A :=
    aim_eq s hj c z t' (hsz n)
  change aim d s j c z t' - η*j ≤ reference d l j s y (sampleSet l s j y (F a)) ∧
    reference d l j s y (sampleSet l s j y (F b)) ≤ aim d s j c z t' + η*j
  rw [he']
  unfold s
  exact ⟨by linarith only [heq,h1,(abs_lt.mp (hn a)).1],
    by linarith only [heq,h2,(abs_lt.mp (hn b)).2]⟩

end Window

/-- Projected positions for the original size witness, conditional on the
single finite number fluctuation bound and the expanding-torus estimate. -/
theorem from_round {C : ℝ} (hc : SizeConstant d C) (hb : SurfaceOrder d)
    (hr : RoundTheorem d) (hfl : FrameDeviation d)
    (hlarge : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, LargeCase d C j ζ) :
    ProjectedPositionsAt d C :=
  projected_positions hc hb hr hfl (Window.mesh_brackets hc.2.1 hr) hlarge

end RoundDrop.Positions
