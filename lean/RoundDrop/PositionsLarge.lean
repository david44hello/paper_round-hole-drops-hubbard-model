-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsEstimate
public import RoundDrop.SubsetCAR
public import RoundDrop.Transfer

/-!
# Hole positions on expanding tori

The key point is that a fixed particle number permits a fixed physical
window. `Expanding.ready` tests the same relative positions at every
anchor and after embedding in any sufficiently long torus. A low-cost
label whose charge is concentrated in a cube can be moved into this
window by `Expanding.one_box`. The cutoff error is paid by the charge
outside the cube. This gives `Expanding.pin` uniformly in the size of
the localization box.

`Expanding.uniform_floor` combines this implication with the limiting
cloud estimate of F. The observation of the holes can be represented
exactly on the finite list of records in the localization formula, even
though that formula asks for a continuous test. `estimate_positions`
then charges failure of the desired event in the energy inequality.

`large_case` has the quantifiers of the expanding-torus input to the main
reduction. `projected_of_round` and `holes_of_round` combine both scaling
regimes, using the signed subset realization for the number tests.
-/

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.Expanding

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Discrete HubbardRegion.Large HubbardRegion.Orbital
open HubbardSurface.Sec1 HubbardSurface.Sec5
variable {W R M E ε C ζ η : ℝ} {t : Sample}

/-- Obtain the positive price of a failed observation from the uniform
concentration of F's limiting clouds and the strict split gap. -/
theorem price (hs : ContinuumSize d C) (hj : 1 ≤ j) (hW : Fits d j W)
    (hl : spanScale d C j ≤ 16*W) (he : 0 < ε)
    (h : Ready d j ζ W (ε/2/2)) {g : ℝ} (hg : 0 < g) :
    ∃ τ δ : ℝ, ∃ N : ℕ, 0 < τ ∧ τ ≤ g ∧ τ ≤ δ ∧
      Controls d j W τ δ ∧ Pin d j ζ W (ε/2) δ N := by
  obtain ⟨δ,hd,N,hpin⟩ := pin hs hj (by linarith [hW.1]) hl (half_pos he) h
  obtain ⟨η,hη,hcloud⟩ := cloud_cube hj hW hd
  let τ := min g (min δ η)
  have hτ : 0 < τ := lt_min hg (lt_min hd hη)
  have hh : τ ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨τ,δ,N,hτ,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    fun v b hv hb => hcloud v b hv (hb.trans_le (add_le_add le_rfl hh)),hpin⟩

lemma clustered_le (hc : Projected d j s ρ) :
    clusteredFailure d C j ζ s ρ ≤ 1 - ballProbability d s j ζ ρ := by
  classical
  rw [le_sub_iff_add_le]
  conv_rhs => rw [← sum_basisProb_eq_one hc.2.2.1]
  rw [clusteredFailure,ballProbability,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases h : NoDouble S ∧ Good d s j ζ (emptySites S)
  · simp [h.1,h.2]
  rw [ite_eq_right h,add_zero]
  split
  · exact le_rfl
  exact basisProb_nonneg hc.2.1 _

/-- The fixed-j expanding-torus passage. The estimate actually controls
the full failure probability, including nonclustered configurations. -/
theorem fixed (hs : ContinuumSize d C) (hj : 1 ≤ j) (hW : Fits d j W)
    (hl : spanScale d C j ≤ 16*W) (hz : 0 < ζ)
    (h : Ready d j ζ W (ζ/8/2/2)) : LargeCase d C j ζ := by
  intro t ρ ht hp he
  have hw : 0 < W := by linarith [hW.1]
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  obtain ⟨g,hg,hgap⟩ := HubbardRegion.penalty (theorem_1_2 d).2 j hj
  obtain ⟨τ,δ,N,hτ,htg,htd,hc,hpin⟩ := price hs hj hW hl (by positivity : 0 < ζ/8) h hg
  let K := 1 + cost (whole d) 1 + g + 2*τ
  have hK : 0 < K := by
    have h₁ := cost_nonnegative (whole d) 1
    unfold K
    positivity
  let u := τ * ζ / 8
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨A,B,hest⟩ := estimate_positions hj hw hτ htg hgap (by positivity : 0 < ζ/8)
    hc htd hpin (by positivity : 0 < u / (2*j)) (by positivity : 0 < u/K)
  obtain ⟨n,⟨ha,hb⟩,hy⟩ := (((ht.1.eventually (eventually_ge_atTop A)).and
    (ht.2.eventually (eventually_ge_atTop B))).and
    (he.eventually_lt_const (lt_add_of_pos_right _ hu))).exists
  have hv := hest _ ha hb (ρ n) (hp n)
  have hγ : 2 * (u / (2*j)) * j = u := by field_simp
  rw [hγ,mul_div_cancel₀ u hK.ne'] at hv
  refine ⟨n,(clustered_le (hp n)).trans (le_of_mul_le_mul_left ?_ hτ)⟩
  unfold u at hv hy
  unfold RoundDrop.energyAt at hy
  linarith only [hv,hy]

end RoundDrop.Positions.Expanding

namespace RoundDrop.Positions

open HubbardCoexistence HubbardRegion HubbardSurface Filter Topology
open HubbardSurface.Sec1
variable {d : Dim}

/-- The expanding-torus input to Theorem 1.2 follows from continuum
roundness for the original witness C. The auxiliary window width may
grow with j, but the accuracy and the finite family are chosen first. -/
theorem large_case (hr : RoundTheorem d) :
    ∀ C, SizeConstant d C → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, LargeCase d C j ζ := by
  intro C hc ζ hz
  have hb : SurfaceOrder d := by
    obtain ⟨c,B,h⟩ := Size.energy_bounds d
    refine ⟨B,h.pos.trans h.large,fun j hj => ⟨?_,h.high j hj⟩⟩
    exact (le_add_of_nonneg_right (mul_nonneg h.pos.le (scale_pos d hj).le)).trans (h.low j hj)
  have hready := Expanding.ready hc.2.1 hb hr (frame_deviation d) ζ hz (ζ/8/2/2) (by positivity)
  filter_upwards [eventually_ge_atTop 1,hready] with j hj h
  let w := spanScale d (max 24 (4*C)) j
  let W := max w (max (spanScale d C j) (8*(stretch d j * radius d)))
  have hw : Large.Fits d j w := Large.fits hc.1 hc.2.1 hj
  have hle : w ≤ W := le_max_left _ _
  have hW : Large.Fits d j W := by
    refine ⟨hw.1.trans hle,fun F hf => ?_⟩
    obtain ⟨p,hp⟩ := hw.2 F hf
    exact ⟨p,hp.trans (Metric.ball_subset_ball (by linarith))⟩
  have hwidth : spanScale d C j ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hl : spanScale d C j ≤ 16*W := by linarith [hW.1]
  exact Expanding.fixed hc.2.1 hj hW hl hz (h W hl ((le_max_right _ _).trans (le_max_right _ _)))

theorem projected_of_round (hr : RoundTheorem d) {C : ℝ} (hc : SizeConstant d C) :
    ProjectedPositionsAt d C :=
  from_large_case hc hr (large_case hr C hc)

/-- The position theorem for both models, with only Theorem 1.1 as input. -/
theorem holes_of_round (hr : RoundTheorem d) : HolesTheorem d :=
  holes_of_positions (HubbardRegion.theorem_1_5 d) fun _ hc =>
    transfer_all (rhoStarConst_pos d) (fun j _ => HubbardRegion.lemma_6_2 d j)
      (projected_of_round hr hc)

end RoundDrop.Positions
