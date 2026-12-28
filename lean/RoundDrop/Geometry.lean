-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Statements
public import HubbardRegion.GeometryBounds

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

theorem power_pos (d : Dim) : 0 < power d := by
  cases d <;> norm_num [power, Dim.toReal]

theorem power_lt (d : Dim) : power d < 1 := by
  cases d <;> norm_num [power, Dim.toReal]

theorem scale_pos (d : Dim) (hj : 1 ≤ j) : 0 < surfaceScale d j :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < j from hj)) _

theorem stretch_pos (d : Dim) (hj : 1 ≤ j) : 0 < stretch d j :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < j from hj)) _

theorem scale_pow {x : ℝ} (hx : 0 ≤ x) (d : Dim) :
    (x ^ (1 / d.toReal)) ^ d.toNat = x := by
  have he : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  rw [← Real.rpow_mul_natCast hx, he, one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]

theorem unit_volume_pos (d : Dim) : 0 < volume.real (Metric.ball (0 : Space d) 1) := by
  apply ENNReal.toReal_pos
  · exact (Metric.measure_ball_pos volume _ one_pos).ne'
  · exact measure_ball_ne_top

theorem radius_pos (hρ : 0 < rhoStarConst d) : 0 < radius d :=
  Real.rpow_pos_of_pos (div_pos (inv_pos.mpr hρ) (unit_volume_pos d)) _

theorem ball_volume_formula (y : Space d) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball y r) =
      r ^ d.toNat * volume.real (Metric.ball (0 : Space d) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hr _).le]
  rfl

theorem reference_volume (hρ : 0 < rhoStarConst d) :
    volume.real (referenceBall d) = (rhoStarConst d)⁻¹ := by
  rw [referenceBall, ball_volume_formula _ (radius_pos hρ)]
  unfold radius
  rw [scale_pow (div_pos (inv_pos.mpr hρ) (unit_volume_pos d)).le,
    div_mul_cancel₀ _ (unit_volume_pos d).ne']

theorem drop_volume (hρ : 0 < rhoStarConst d) (hj : 1 ≤ j) (y : Space d) :
    volume.real (dropBall d j y) = (j : ℝ) * (rhoStarConst d)⁻¹ := by
  rw [dropBall, ball_volume_formula _ (mul_pos (stretch_pos d hj) (radius_pos hρ)),
    mul_pow, mul_assoc, ← ball_volume_formula (0 : Space d) (radius_pos hρ)]
  rw [show stretch d j ^ d.toNat = (j:ℝ) from scale_pow (Nat.cast_nonneg _) d,
    show volume.real (Metric.ball (0 : Space d) (radius d)) = (rhoStarConst d)⁻¹ from
      reference_volume hρ]

theorem stretch_large (d : Dim) : Tendsto (stretch d) atTop atTop := by
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  exact (tendsto_rpow_atTop (by positivity : 0 < 1 / d.toReal)).comp
    tendsto_natCast_atTop_atTop

/-- A part of the drop inside the reference ball and a far point of
support already give the diameter test needed for the lower density bound. -/
theorem support_trap {F : Tuple d j} {y : Space d} {R r b : ℝ}
    (he : HubbardRegion.support (whole d) F =ᵐ[volume] phase F)
    (hl : LowerDensity (whole d) F (fun _ => True) b)
    (hr : 1 ≤ r)
    (hsmall : volume (symmDiff (phase F) (Metric.ball y R)) < volume (Metric.ball y R))
    (hgap : volume (symmDiff (phase F) (Metric.ball y R)) < ENNReal.ofReal (b*r^d.toNat)) :
    HubbardRegion.support (whole d) F ⊆ Metric.ball y (R + 2*r) := by
  have hint : ∃ z ∈ HubbardRegion.support (whole d) F, z ∈ Metric.ball y R := by
    by_contra! h
    apply hsmall.not_ge
    apply measure_mono_ae
    filter_upwards [he] with z hz
    intro hzB
    have hn : z ∉ phase F := fun hp => h z (hz.symm ▸ hp) hzB
    exact Set.mem_symmDiff.mpr (Or.inr ⟨hzB, hn⟩)
  obtain ⟨z, hz, hzB⟩ := hint
  intro x hx
  by_contra hfar
  have hd : R + 2*r ≤ dist x y := le_of_not_gt hfar
  have hsep : ∀ w ∈ Metric.ball y R, 2*r < dist w x := by
    intro w hw
    have hw' := Metric.mem_ball.mp hw
    linarith [dist_triangle x w y, dist_comm w x]
  have ht : DiameterExceeds (whole d) (HubbardRegion.support (whole d) F) (2*r) := by
    refine ⟨x, hx, z, hz, ?_⟩
    simpa only [whole, Set.image_id, Metric.mem_closedBall, not_le] using hsep z hzB
  have hm : phase F ∩ localBall (whole d) x r ⊆ symmDiff (phase F) (Metric.ball y R) := by
    rintro w ⟨hw, hw'⟩
    have hdist : dist w x < r := by
      simpa only [localBall, whole, Set.image_id, Metric.mem_ball] using hw'
    exact Set.mem_symmDiff.mpr (Or.inl ⟨hw, fun hb => by linarith [hsep w hb]⟩)
  have hle := hl x hx r hr ht trivial
  exact hgap.not_ge ((ENNReal.ofReal_le_of_le_toReal hle).trans (measure_mono hm))

end RoundDrop
