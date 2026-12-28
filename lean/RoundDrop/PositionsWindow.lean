-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsCount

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

/-- Roundness and the original cube bound imply enough room for a
single chart on the doubled reference ball. -/
theorem room (hs : ContinuumSize d C) (hr : RoundTheorem d) : 4 * radius d ≤ C := by
  have hρ := rhoStarConst_pos d
  have hR := radius_pos hρ
  let ε := volume.real (Metric.ball (0 : Space d) (radius d / 8)) / 2
  have he : 0 < ε := half_pos (ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ (by positivity : 0 < radius d / 8)).ne' measure_ball_ne_top)
  obtain ⟨j,hj,hshape⟩ := ((eventually_ge_atTop 1).and (hr.2.2 _ he)).exists
  obtain ⟨F,hF⟩ := (theorem_1_1 d j hj).1.1
  obtain ⟨y,_,_,hvol⟩ := hshape F hF
  obtain ⟨z,hz⟩ := ((hs j hj).1 F hF).1
  have ha : HubbardRegion.support (whole d) F =ᵐ[volume] phase F :=
    (((theorem_1_2 d).1 j hj).1 F hF).2.2
  let b := stretch d j * radius d
  have hL := stretch_pos d hj
  have hb : 0 < b := mul_pos hL hR
  let i := firstAxis (d := d)
  have cap (v : Space d) (hv : ‖v‖ = 3*b/4) :
      ∃ x : Space d, |x i - z i| ≤ spanScale d C j / 8 ∧ |x i - (y i + v i)| < b/8 := by
    by_contra! hn
    have hsub : Metric.ball (y+v) (b/8) ≤ᵐ[volume] symmDiff (phase F) (dropBall d j y) := by
      filter_upwards [ha] with x hx
      intro hm
      have hm' := Metric.mem_ball.mp hm
      have hcap := (PiLp.norm_apply_le (x-(y+v)) i).trans_lt (show ‖x-(y+v)‖ < b/8 by
        rwa [← dist_eq_norm])
      rw [PiLp.sub_apply,PiLp.add_apply,Real.norm_eq_abs] at hcap
      have hh : dist (y+v) y = 3*b/4 := by rw [dist_eq_norm,add_sub_cancel_left,hv]
      exact Set.mem_symmDiff.mpr (Or.inr ⟨Metric.mem_ball.mpr
        ((dist_triangle x (y+v) y).trans_lt (by change _ < b; linarith)),
        fun h => hcap.not_ge (hn x (hz _ ((Iff.of_eq hx).mpr h) i))⟩)
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono_ae hsub).trans hvol)
    rw [ENNReal.toReal_ofReal (mul_nonneg he.le (Nat.cast_nonneg _))] at hle
    have hv' : volume.real (Metric.ball (y+v) (b/8)) = (j:ℝ)*(2*ε) := by
      rw [show 2*ε = volume.real (Metric.ball (0 : Space d) (radius d / 8)) by unfold ε; ring,
        ball_volume_formula _ (by positivity),
        ball_volume_formula _ (by positivity : 0 < radius d / 8)]
      rw [show b/8 = stretch d j * (radius d / 8) by unfold b; ring,mul_pow,
        show stretch d j ^ d.toNat = (j:ℝ) from scale_pow (Nat.cast_nonneg _) d,mul_assoc]
    change volume.real _ ≤ _ at hle
    rw [hv'] at hle
    linarith only [hle,mul_pos he (Nat.cast_pos.mpr hj : 0 < (j:ℝ))]
  let v : Space d := EuclideanSpace.single i (3*b/4)
  have hv : ‖v‖ = 3*b/4 := by simp [v,Real.norm_eq_abs,hb.le]
  obtain ⟨x,hx,hx'⟩ := cap v hv
  obtain ⟨u,hu,hu'⟩ := cap (-v) (by rw [norm_neg,hv])
  have hvi : v i = 3*b/4 := by simp [v]
  rw [hvi] at hx'
  rw [PiLp.neg_apply,hvi] at hu'
  apply le_of_mul_le_mul_right _ hL
  have heq : spanScale d C j = C * stretch d j := rfl
  linarith only [heq,(abs_le.mp hx).2,(abs_le.mp hu).1,(abs_lt.mp hx').1,
    (abs_lt.mp hu').2,hb,show b = stretch d j * radius d from rfl]

def mapPoint (s : Sample) (c : Space d) (w : ℝ) (x : Space d) :=
  (periodic d (side s)).cover (w • x + c)

def domain (d : Dim) := Metric.ball (0 : Space d) (2 * radius d)

lemma mem_affine {u : Space d} {r : ℝ} (hw : 0 < w) :
    w • u + c ∈ Metric.ball c (w*r) ↔ u ∈ Metric.ball (0 : Space d) r := by
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos hw,mul_lt_mul_iff_right₀ hw,Metric.mem_ball,dist_zero_right]

lemma injective_on (s : Sample) (hw : 0 < w) (hl : w*(2*radius d) ≤ s.L/2) :
    Set.InjOn (mapPoint s c w) (domain d) := by
  obtain ⟨U,hU,hball⟩ := half_chart c (side s)
  have h (x) (hx : x ∈ domain d) : w • x + c ∈ U :=
    hball (Metric.ball_subset_ball hl ((mem_affine hw).mpr hx))
  intro x hx y hy he
  exact smul_right_injective _ hw.ne' (add_right_cancel (hU.inj (h _ hx) (h _ hy) he))

lemma vol_affine (c : Space d) (hw : 0 < w) (A : Set (Space d)) :
    volume.real {x | w⁻¹ • (x-c) ∈ A} = w^d.toNat * volume.real A := by
  change (volume ((fun x => x + -c) ⁻¹' ((w⁻¹ • ·) ⁻¹' A))).toReal = _
  rw [measure_preimage_add_right,Measure.addHaar_preimage_smul volume (inv_ne_zero hw.ne'),
    finrank_euclideanSpace_fin,inv_pow,inv_inv,abs_of_pos (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma affine_pull {z : Space d} {r : ℝ} (hw : 0 < w) :
    w⁻¹ • (z-c) ∈ Metric.ball (0 : Space d) r ↔ z ∈ Metric.ball c (w*r) := by
  rw [← mem_affine (c := c) hw,smul_inv_smul₀ hw.ne',sub_add_cancel]

def weight (d : Dim) (A : Set (Space d)) := volume.real (A ∩ referenceBall d)

lemma aim_eq (s : Sample) (hj : 1 ≤ j) (c z : Space d) (t : ℝ)
    (hl : stretch d j * s.R d * (2*radius d) ≤ s.L/2) :
    aim d s j c z t = rhoStarConst d * (j:ℝ) *
      weight d (mapPoint s c (stretch d j * s.R d) ⁻¹' torusBall s z t) := by
  let w := stretch d j * s.R d
  have hw := mul_pos (stretch_pos d hj) (s.R_pos d)
  have hr := radius_pos (rhoStarConst_pos d)
  obtain ⟨U,hU,hball⟩ := half_chart c (side s)
  have hsub : Metric.ball c (w*radius d) ⊆ U :=
    (Metric.ball_subset_ball (show w*radius d ≤ (s.L:ℝ)/2 by
      unfold w; linarith [mul_pos hw hr])).trans hball
  have he := hU.on_ball (hU.measurable z t).nullMeasurableSet hsub
  let A := mapPoint s c w ⁻¹' torusBall s z t
  have hset : Metric.ball c (w*radius d) ∩
      ((periodic d (side s)).cover ⁻¹' torusBall s z t ∩ U) =
      {x | w⁻¹ • (x-c) ∈ A ∩ referenceBall d} := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,A,Set.mem_preimage,mapPoint,referenceBall,
      affine_pull hw,show w = stretch d j * s.R d from rfl,smul_inv_smul₀ hw.ne',sub_add_cancel]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hsub h.2⟩⟩
  change (periodic d (side s)).vol (torusBall s c (w*radius d) ∩ torusBall s z t) =
    volume (Metric.ball c (w*radius d) ∩
      ((periodic d (side s)).cover ⁻¹' torusBall s z t ∩ U)) at he
  rw [hset] at he
  unfold aim
  rw [show stretch d j * radius d * s.R d = w*radius d by unfold w; ring,measureReal_def,he]
  change rhoStarConst d / _ * volume.real {x | w⁻¹ • (x-c) ∈ A ∩ referenceBall d} =
    rhoStarConst d * (j:ℝ) * weight d A
  rw [vol_affine _ hw]
  unfold weight
  rw [mul_pow,show stretch d j ^ d.toNat = (j:ℝ) from scale_pow (Nat.cast_nonneg _) d]
  have := s.R_pos d
  field_simp

end Window
end RoundDrop.Positions
