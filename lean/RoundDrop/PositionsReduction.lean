-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsCount
public import RoundDrop.PositionsThreshold

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardSurface.Sec1
variable {C ε η ζ τ : ℝ}

/-- Choose the allowed fraction of missing charge before taking j large. -/
lemma small_loss (h : FrameDeviation d) (hη : 0 < η) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ∀ (s : Sample) (u : Label d j s)
      (Ω : Finset (Sites d s)) (F : Frame (u.kernel Ω) j), F.loss ≤ 2*(ε*j) →
      ∀ A, chance u (fun X => η*j ≤ |count A X - traceOn F A|) ≤ τ := by
  obtain ⟨δ,hδ,hk⟩ := number_error η (Real.sqrt τ) hη (Real.sqrt_pos.mpr hτ)
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1,hk] with j hj hk'
  obtain ⟨k,hk,he⟩ := hk'
  intro s u Ω F hF A
  exact (Real.sqrt_le_sqrt_iff hτ.le).mp
    ((h j hj s u Ω F A η hη k hk).trans (he _ F.nonneg (by linarith only [hF])))

/-- Fixed-period part of the reduction. The minimizing tuple chosen by
the occupation estimate has the same support as the one identified by the
joint position law. This allows a single Euclidean center throughout. -/
theorem bounded_case (hs : ContinuumSize d C) (hb : SurfaceOrder d)
    (hr : RoundTheorem d) (hfl : FrameDeviation d) (hmesh : MeshBrackets d C)
    (ζ : ℝ) (hz : 0 < ζ) : ∀ᶠ j in atTop, BoundedCase d C j ζ := by
  let η := min (ζ/4) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have hηζ : 4*η ≤ ζ := by linarith [show η ≤ ζ/4 from min_le_left _ _]
  obtain ⟨N,hN⟩ := hmesh η hη (min_le_right _ _)
  let τ := ζ / 4 / ((N:ℝ)+1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hNτ : N*τ ≤ ζ/4 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hτ.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨ε,hε,hloss⟩ := small_loss hfl hη hτ
  filter_upwards [eventually_ge_atTop 1,hr.2.2 _ (half_pos hη),Path.purity hs hb ε hε,
    hloss,hN] with j hj hshape hpure hsmall htests
  intro l hl p hside
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  obtain ⟨f,P,T,r,h⟩ := p.compact hj
  obtain ⟨k,B,G,hk,hB,hG,hphase,hstrong⟩ := h.select_basis hs hj hl
    (mul_pos hε hj') (hpure l hl p f P T r h)
  obtain ⟨F,U,hF⟩ := lift_minimum hs hj hl hG
  obtain ⟨y,hin,hdisc,_⟩ := hshape F hF.minimum
  have hsup : region P = HubbardRegion.support (periodic d l) G := by
    rw [h.support,HubbardRegion.support,HubbardRegion.support,Measure.restrict_congr_set hphase]
  have hball := hsup.symm ▸ hF.ball hj hin
  have hinside := p.containment h hj (rhoStarConst_pos d) (half_lt_self hη) hball
  have ht := trace_uniform p (k := f ∘ k) B hG hstrong (mul_pos hη hj')
  have hconv := (h.mono.comp hk).tendsto_atTop
  intro hbad
  obtain ⟨n,⟨⟨hno,hA⟩,htrace⟩,hi⟩ :=
    ((((hconv.eventually hbad).and (hconv.eventually (htests l hl p.t p.scale hside y))).and ht).and
      (hk.tendsto_atTop.eventually (hinside.eventually_const_lt
        (show 1-ζ/4 < 1 by linarith)))).exists
  obtain ⟨A,hA⟩ := hA
  apply hno
  refine Path.success_of_frame (rhoStarConst_pos d) hj hη hηζ hA (B n) hi.le ?_ hNτ
    (hsmall _ _ _ (B n) (hB n))
  intro W
  have htr := htrace W
  have htest := hF.reference_bound y (p.t (f (k n))) W
  refine (abs_sub_le _ _ _).trans ((add_le_add htr.le (htest.trans hdisc)).trans ?_)
  linarith only [mul_pos hη hj']

/-- Combine a finite CAR inequality, the periodic mesh comparison,
and localization in the expanding torus case. PositionsResult supplies
the mesh comparison uniformly for every valid size witness. -/
theorem projected_positions (hc : SizeConstant d C) (hb : SurfaceOrder d)
    (hr : RoundTheorem d) (hfl : FrameDeviation d) (hmesh : MeshBrackets d C)
    (hlarge : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, LargeCase d C j ζ) :
    ProjectedPositionsAt d C :=
  projected hc (bounded_case hc.2.1 hb hr hfl hmesh) hlarge

end RoundDrop.Positions
