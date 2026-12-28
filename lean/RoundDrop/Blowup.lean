-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupLimit
public import RoundDrop.Positivity
public import RoundDrop.Identity
public import RoundDrop.CompactPhase

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable {c C : ℝ}

/-- The rough constant 5 suffices irrespective of the pointwise rank.
It allows use of the raw gradient estimate directly in CubeBound. -/
lemma kinetic_bound {j : ℕ} (F : Tuple d j) (x : Space d) :
    kineticDensity F x ≤ 5 * rawGradient F x := by
  unfold kineticDensity rawGradient
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let v := F.grad i a x
  let u := project F x v
  have hu : ‖u‖ ≤ ‖v‖ := Ortho.project_contraction F x v
  have hd : ‖v - u‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans (by linarith)
  change ‖u‖^2 + alpha d * ‖v-u‖^2 ≤ 5 * ‖v‖^2
  calc
    _ ≤ ‖v‖^2 + 1 * (2 * ‖v‖)^2 := by
      apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu _)
      apply mul_le_mul (alpha_le_one _) (pow_le_pow_left₀ (norm_nonneg _) hd _) (sq_nonneg _)
      exact zero_le_one
    _ = _ := by ring

theorem controlled_of_bounds (hb : Size.Bounds d c C) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
      Controlled (pureState F) K := by
  obtain ⟨A,hA,h⟩ := density_of_bounds hb
  refine ⟨5*A, by positivity, fun j hj F hf => ?_⟩
  obtain ⟨hr,hg,_⟩ := h j hj F hf
  refine ⟨(state_of_min hb hj hf).1, ?_, fun y => ?_⟩
  · rw [pure_rho]
    exact hr.mono fun x hx => by linarith
  have hi : Integrable (rawGradient F) volume := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun a _ => ((hf.1.1.1 i).2 a).1.integrable_norm_pow (p := 2) (by decide)
  have hk : Integrable (kineticDensity F) volume := Ortho.integrable_cost hf.1.1.1
  rw [integral_congr_ae (ae_restrict_of_ae (pure_kinetic hf.1))]
  calc
    _ ≤ ∫ x in ball y 1, 5 * rawGradient F x :=
      integral_mono hk.integrableOn (hi.const_mul _).integrableOn (kinetic_bound F)
    _ ≤ 5*A := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hg y) (by norm_num)

/-- Step 1 input only. Centers are selected beforehand. There is no
signed domination or lower energy estimate in this compactness input. -/
def Extraction (d : Dim) : Prop :=
  ∀ (N : ℕ → ℕ) (F : ∀ i, Tuple d (N i)) (b : ℕ → Space d) (R : ℝ),
    Tendsto N atTop atTop → (∀ i, 1 ≤ N i) → (∀ i, Minimizes (whole d) (F i)) →
    0 < R → (∀ i, Confined (F i) (b i) R) →
    ∃ (k : ℕ → ℕ) (p : LimitData d), StrictMono k ∧ Profile d p.E ∧
      PerimeterMeasure p.E p.β ∧
      p.Convergence (N ∘ k) (fun i => F (k i)) (b ∘ k) (fun i => pureState (F (k i)))

/-- The analytic input about smoothing the cutoffs for controlled
minimizers. The fixed test in AverageComparison is evaluated at finite j. -/
def Smoothing (d : Dim) : Prop :=
  ∀ (N : ℕ → ℕ) (F : ∀ i, Tuple d (N i)) (b : ℕ → Space d) (R : ℝ),
    Tendsto N atTop atTop → (∀ i, 1 ≤ N i) → (∀ i, Minimizes (whole d) (F i)) →
    0 < R → (∀ i, Confined (F i) (b i) R) →
    ∃ θ : RoundDrop.Cutoff, AverageComparison θ N F b

/-- Conditional reduction of the full Proposition 5.2, using the
physical cube bound. The two BV inputs concern only E and its perimeter
measure. No positive sign for the limiting action is assumed. -/
theorem lower_of_cube (hb : Size.Bounds d c C) (hsize : SizeResult d)
    (hσ : 0 ≤ sigma d) (hex : ExcessBound d) (hcell : CubeBound d)
    (hcomp : Extraction d) (hsm : Smoothing d)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Tangent p x) : Lower d := by
  intro N F ht hn hf
  obtain ⟨R,hR,hsize',_⟩ := hsize
  choose b hconf using fun i => choose_center hR hsize' (hn i)
    (((HubbardRegion.theorem_1_2 d).1 _ (hn i)).1) (hf i)
  obtain ⟨k,p,hk,hE,hβ,hc⟩ := hcomp N F b R ht hn hf hR hconf
  have htk := ht.comp hk.tendsto_atTop
  obtain ⟨θ,ha⟩ := hsm (N ∘ k) (fun i => F (k i)) (b ∘ k) R htk
    (fun i => hn (k i)) (fun i => hf (k i)) hR (fun i => hconf (k i))
  obtain ⟨K,hK,hreg⟩ := controlled_of_bounds hb
  obtain ⟨M,_,hm⟩ := Compact.minimizer_control hb hex
  have hr (i : ℕ) := hreg _ (hn (k i)) _ (hf (k i))
  have hcube := cubes_of_comparison hσ hcell htk (fun i => hn (k i)) hc hK hr
    (fun i => (hr i).1.defects_integrable) (fun i => hm _ (hn (k i)) _ (hf (k i))) ha
  have : IsFiniteMeasure p.β := hβ.1
  have : IsFiniteMeasure p.μ₁ := hc.2.1.1
  have : IsFiniteMeasure p.μ₂ := hc.2.2.1.1
  have hdom := dominates_of_cubes hσ hcube (hp p hE hβ) (htan p hE hβ)
  exact ⟨k, b ∘ k, fun i => pureState (F (k i)), p, hk,
    fun i => state_of_min hb (hn (k i)) (hf (k i)), hE, hβ, hc, hdom,
    global_lower (fun i => hf (k i)) (fun i => hconf (k i)) hc hβ hdom⟩

/-- The same reduction starting with the two inputs to Proposition 4.3. -/
theorem lower_of_joining (hb : Size.Bounds d c C) (hsize : SizeResult d)
    (hσ : 0 ≤ sigma d) (hex : ExcessBound d) (hj : Joining d) (hcb : CompletedBound d)
    (hcomp : Extraction d) (hsm : Smoothing d)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Tangent p x) : Lower d :=
  lower_of_cube hb hsize hσ hex (cube_of_joining hj hcb) hcomp hsm hp htan

end RoundDrop.Blowup
