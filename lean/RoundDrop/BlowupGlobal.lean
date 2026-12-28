-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Pure
public import HubbardRegion.Existence.Expanding
public import HubbardRegion.Size

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

open HubbardRegion.Cutoff

variable {j : ℕ} {F : Tuple d j} {b : Space d} {R : ℝ}

def scaledPoint (j : ℕ) (b x : Space d) := (stretch d j)⁻¹ • (x - b)

def Confined (F : Tuple d j) (b : Space d) (R : ℝ) : Prop :=
  ∀ᵐ x ∂volume, x ∈ phase F → ‖scaledPoint j b x‖ ≤ R

/-- Select centers before extracting the subsequence, using only the
whole-space part of F's size bound. -/
lemma choose_center {C : ℝ} (hC : 0 < C) (hsize : ContinuumSize d C)
    (hj : 1 ≤ j) (hc : ConnectedMinimizers (whole d) j)
    (hf : Minimizes (whole d) F) : ∃ b, Confined F b C := by
  obtain ⟨b,hb⟩ := ((hsize j hj).1 F hf).1
  refine ⟨b, ?_⟩
  filter_upwards [(hc F hf).2.2] with x hx
  intro hp
  have hm : x ∈ HubbardRegion.support (whole d) F := hx.symm ▸ hp
  have hs := stretch_pos d hj
  have hi (i : Fin d.toNat) : ‖scaledPoint j b x i‖ ≤ C/8 := by
    rw [scaledPoint, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      inv_mul_le_iff₀ hs, PiLp.sub_apply, Real.norm_eq_abs]
    exact (hb x hm i).trans_eq (by unfold spanScale stretch; ring)
  rw [← sq_le_sq₀ (norm_nonneg _) hC.le, EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d.toNat, (C/8)^2 := by
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
    _ = (d.toNat : ℝ) * (C/8)^2 := by simp
    _ ≤ C^2 := by
      have hd : (d.toNat : ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
      nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (C/8))]

/-- Test functions constant in a neighborhood of almost every occupied
point see the full excess. The gradients vanish off the phase by F. -/
lemma energy_on_phase (hf : Minimizes (whole d) F) {f : Space d → ℝ}
    (h : ∀ᵐ x ∂volume, x ∈ phase F → f =ᶠ[𝓝 x] fun _ => 1) :
    (pureState F).localEnergy f = energyAt d j - kappaConst d * j := by
  have ha := hf.1.1.1
  have hc := Closure.chart_whole (d := d)
  have hv : Closure.Vanish volume F := Closure.vanish_of_components (D := whole d)
    (fun i a => Closure.chart_zero hc (ha i).1 ((ha i).2 a).1
      (Closure.interior_zero hc.1 (Closure.lift_interior hc ha) i a))
  rw [← pure_excess hf]
  apply integral_congr_ae
  filter_upwards [h, hv, pure_kinetic hf.1] with x hx hz hk
  by_cases hp : x ∈ phase F
  · have he := hx hp
    simp [dAxis, he.eq_of_nhds, he.fderiv_eq]
  · simp [Orbitals.localExcess, hk, pure_rho, pure_region, hp, kineticDensity,
      project, hz hp, density, zero_off_phase F hp, Orbitals.halfSlope, pure_sum]

private lemma cutoff_one {n : ℕ} {y : Space d} (hy : ‖y‖ ≤ (n:ℝ)) :
    cutoff d n =ᶠ[𝓝 y] fun _ => 1 := by
  let χ : ContDiffBump (0 : Space d) := ⟨1, 2, one_pos, by norm_num⟩
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖y‖ < (n:ℝ)+1 by linarith))] with z hz
  apply χ.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  change ‖z‖ ≤ ((n:ℝ)+1)*1
  rw [mul_one]
  exact le_of_lt hz

lemma localized_eq (hf : Minimizes (whole d) F) (hb : Confined F b R)
    {n : ℕ} (hn : R ≤ (n:ℝ)) :
    (pureState F).localEnergy (fun x => cutoff d n (scaledPoint j b x)) / surfaceScale d j =
      normalized d j := by
  unfold normalized
  congr 1
  apply energy_on_phase hf
  filter_upwards [hb] with x hx hp
  have ht : Continuous (scaledPoint j b) := by unfold scaledPoint; fun_prop
  exact (cutoff_one ((hx hp).trans hn)).comp_tendsto (ht.tendsto x)

lemma cutoff_limit (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ y, cutoff d n y ∂μ) atTop (𝓝 (μ.real Set.univ)) := by
  have he : (∫ _ : Space d, (1:ℝ) ∂μ) = μ.real Set.univ := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (cutoff_smooth d n).continuous.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (cutoff_small n)) ?_
  exact ae_of_all _ fun y => tendsto_const_nhds.congr'
    ((cutoff_eventually y).mono fun _ h => h.eq_of_nhds.symm)

variable {N : ℕ → ℕ} {F' : ∀ i, Tuple d (N i)} {b' : ℕ → Space d} {p : LimitData d}

/-- All large cutoff tests yield the same limit of the normalized energies.
Exhaustion then identifies it with the entire signed mass, even if the
individual defect measures are not supported in the confining ball. -/
theorem total_limit (hf : ∀ i, Minimizes (whole d) (F' i))
    (hb : ∀ i, Confined (F' i) (b' i) R)
    (hc : p.Convergence N F' b' (fun i => pureState (F' i))) :
    Tendsto (fun i => normalized d (N i)) atTop
      (𝓝 (p.μ₁.real Set.univ - (1-alpha d) * p.μ₂.real Set.univ)) := by
  obtain ⟨_,h₁,h₂,_,h⟩ := hc
  have : IsFiniteMeasure p.μ₁ := h₁.1
  have : IsFiniteMeasure p.μ₂ := h₂.1
  have ht (n : ℕ) (hn : R ≤ (n:ℝ)) :
      Tendsto (fun i => normalized d (N i)) atTop (𝓝 (p.action (cutoff d n))) :=
    (h _ (cutoff_smooth d n) (cutoff_compact d n)).congr
      (fun i => localized_eq (hf i) (hb i) hn)
  obtain ⟨m,hm⟩ := exists_nat_ge R
  have hu : Tendsto (fun n => p.action (cutoff d n)) atTop
      (𝓝 (p.μ₁.real Set.univ - (1-alpha d) * p.μ₂.real Set.univ)) :=
    (cutoff_limit p.μ₁).sub ((cutoff_limit p.μ₂).const_mul _)
  have he : (fun _ : ℕ => p.action (cutoff d m)) =ᶠ[atTop] fun n => p.action (cutoff d n) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
    exact tendsto_nhds_unique (ht m hm) (ht n hn)
  rw [← tendsto_nhds_unique (tendsto_const_nhds (x := p.action (cutoff d m))) (hu.congr' he.symm)]
  exact ht m hm

theorem global_lower (hf : ∀ i, Minimizes (whole d) (F' i))
    (hb : ∀ i, Confined (F' i) (b' i) R)
    (hc : p.Convergence N F' b' (fun i => pureState (F' i)))
    (hβ : PerimeterMeasure p.E p.β) (hd : p.Dominates) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      sigma d * (OptimalBalls.perimeter p.E).toReal ≤ normalized d (N i) + ε := by
  intro ε he
  rw [← hβ.2.1]
  have ht := total_limit hf hb hc
  have h := hd Set.univ MeasurableSet.univ
  filter_upwards [(ht.add_const ε).eventually_const_lt (h.trans_lt (lt_add_of_pos_right _ he))]
    with i hi
  exact hi.le

end RoundDrop.Blowup
