-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Profile
public import RoundDrop.Deviation

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

lemma tuple_integrable {F : Tuple d j} (hf : Competitor (whole d) F) :
    Integrable (density F) volume :=
  integrable_finsetSum _ fun i _ => (hf.1.1 i).1.integrable_norm_pow (p := 2) (by decide)

lemma tuple_phase {F : Tuple d j} (hf : Competitor (whole d) F) :
    NullMeasurableSet (phase F) volume :=
  (tuple_integrable hf).aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi

theorem shape_of_phase (hρ : 0 < rhoStarConst d)
    (hconn : ∀ n : ℕ, 1 ≤ n → ConnectedMinimizers (whole d) n)
    (hgeo : GeometricEstimates d) (hv : PhaseLimit d) (hu : UniformDensity d) :
    ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n : ℕ in atTop, ∀ F : Tuple d n, Minimizes (whole d) F → Shape F ζ := by
  obtain ⟨_, _, _, _, δ, _, _, _, _, _, hd, _, hg⟩ := hgeo
  intro ζ hz
  obtain ⟨η, he, ht⟩ := containment hρ hd hz
  let τ := min η (min ζ (ζ / 2 / rhoStarConst d))
  have hτ : 0 < τ := by unfold τ; positivity
  filter_upwards [eventually_ge_atTop 1, ht, hv τ hτ, hu (ζ/2) (half_pos hz)] with n hn htr hvol hden
  intro F hf
  obtain ⟨y, hy⟩ := hvol F hf
  have hle (r : ℝ) (h : τ ≤ r) :
      volume (symmDiff (phase F) (dropBall d n y)) ≤ ENNReal.ofReal (r*n) :=
    hy.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)))
  have hset := (hconn n hn F hf).2.2
  have hlow := ((hg n hn).1 F hf).2.2
  refine ⟨y, htr F y hset hlow (hle _ (min_le_left _ _)), ?_,
    hle _ ((min_le_right _ _).trans (min_le_left _ _))⟩
  have bound := transport_discrepancy volume _ (tuple_integrable hf.1) _ hρ.le
    (phase F) (dropBall d n y) (tuple_phase hf.1) measurableSet_ball.nullMeasurableSet
    hf.1.2.1 measure_ball_ne_top
  have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hle _ ((min_le_right _ _).trans (min_le_right _ _)))
  rw [ENNReal.toReal_ofReal (by positivity)] at hs
  refine bound.trans ((add_le_add (hden F hf) (mul_le_mul_of_nonneg_left hs hρ.le)).trans ?_)
  exact le_of_eq (by field_simp; ring)

/-- The deduction in Section 7 from the cell coefficient, compactness and
lower bound, recovery estimate, uniform density and classical isoperimetry. -/
theorem round_of_profiles (hρ : 0 < rhoStarConst d)
    (hmin : ∀ n : ℕ, 1 ≤ n → Attained (whole d) n)
    (hconn : ∀ n : ℕ, 1 ≤ n → ConnectedMinimizers (whole d) n)
    (hgeo : GeometricEstimates d) (hiso : Isoperimetry d)
    (hp : 0 < sigma d) (hl : LowerProfile d) (hu : Upper d) (hd : UniformDensity d) :
    RoundTheorem d :=
  ⟨hp, profile_energy hp hiso hl hu hmin,
    shape_of_phase hρ hconn hgeo (profile_shape hp hiso hl hu) hd⟩

end RoundDrop
