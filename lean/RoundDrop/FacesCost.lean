-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesTrace
public import RoundDrop.FacesBoxes
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set HubbardSurface.Sec1
open scoped Classical

variable {d : Dim} {ι : Type} [Fintype ι] {q : ι → Tile d} {ψ : Space d → ℝ}
  {s : ℝ} {c : Layer d} {u : Orbitals d} {W A : Set (Space d)}

/-- Local densities required of the spectral expansion of a finite
superposition of the rotated cell cores and the common cut-off sea. -/
structure Copies (c : Layer d) (s : ℝ) (q : ι → Tile d) (ψ : Space d → ℝ)
    (u : Orbitals d) : Prop where
  trial : u.Trial
  inside : ∀ i, ∀ᵐ x ∂volume.restrict ((q i).box s),
    u.rho x = c.rho ((q i).coord x) ∧ u.kineticAt x = c.kineticAt ((q i).coord x)
  outside : ∀ᵐ x ∂volume.restrict (covered s q)ᶜ,
    u.rho x = rhoStarConst d * ψ x ^ 2 ∧
    u.kineticAt x = rhoStarConst d * ‖fderiv ℝ ψ x‖ ^ 2 +
      (kappaConst d * rhoStarConst d - aCost d) * ψ x ^ 2

/-- Open analytic input from the cell construction in Section 4.
This is local in space and applies at one fixed scale, with arbitrary
disjoint boxes and one common spin direction. -/
def FiniteGluing (d : Dim) : Prop :=
  ∀ (c : Layer d) (s : ℝ), 1 ≤ s → c.IsCell s →
    ∀ (ι : Type) [Fintype ι] (q : ι → Tile d) (ψ : Space d → ℝ),
      LipschitzWith 1 ψ → HasCompactSupport ψ → (∀ x, ψ x ∈ Icc (0:ℝ) 1) →
      Fits s q ψ → ∃ u, Copies c s q ψ u

/-- The wall is flat on the boxes and saturated off a measurable layer A. -/
structure Skin (W A : Set (Space d)) (ψ : Space d → ℝ) : Prop where
  lip : LipschitzWith 1 ψ
  range : ∀ x, ψ x ∈ Icc (0:ℝ) 1
  body : ∀ x, x ∈ W ↔ 0 < ψ x
  layer : ∀ x, 0 < ψ x → ψ x < 1 → x ∈ A
  bounded : Bornology.IsBounded W
  meas : MeasurableSet A
  sub : A ⊆ W

lemma Skin.measurable (h : Skin W A ψ) : MeasurableSet W := by
  rw [show W = {x | 0 < ψ x} from Set.ext h.body]
  exact measurableSet_lt measurable_const h.lip.continuous.measurable

lemma Skin.compact (h : Skin W A ψ) : HasCompactSupport ψ := by
  apply HasCompactSupport.intro (Metric.isCompact_of_isClosed_isBounded
    (isClosed_closure (s := W)) h.bounded.closure)
  intro x hx
  exact le_antisymm (not_lt.mp fun hp => hx (subset_closure ((h.body x).mpr hp))) (h.range x).1

def charge (c : Layer d) (x : Space d) :=
  c.kineticAt x - kappaConst d * c.rho x + aCost d * c.occupied.indicator (fun _ => 1) x

def defectMass (c : Layer d) (x : Space d) :=
  c.rho x - {y : Space d | 0 < wall y}.indicator (fun _ => rhoStarConst d) x

def massShift (c : Layer d) (s : ℝ) :=
  ∫ x in OptimalBalls.cube d.toNat s, defectMass c x

lemma cell_occupied (hc : c.IsCell s) (x : Space d) : 0 < c.rho x ↔ x ∈ c.occupied := by
  have h0 := hc.1.state.density_nonneg x
  have h1 := rhoStarConst_pos d
  change 0 < c.core.rho x + rhoStarConst d * c.ψ x ^ 2 ↔ 0 < c.core.rho x ∨ c.ψ x ≠ 0
  by_cases hz : c.ψ x = 0
  · simp [hz]
  exact iff_of_true (add_pos_of_nonneg_of_pos h0 (mul_pos h1 (sq_pos_of_ne_zero hz))) (Or.inr hz)

lemma Copies.cost_tiles (h : Copies c s q ψ u) (hc : c.IsCell s) (hs : 1 ≤ s)
    (hf : Fits s q ψ) :
    (∫ x in covered s q, u.localExcess x) =
      c.price s * (Fintype.card ι * (2*s)^(d.toNat-1)) := by
  have he : ∀ i, ∀ᵐ x ∂volume.restrict ((q i).box s),
      u.localExcess x = charge c ((q i).coord x) := by
    intro i
    filter_upwards [h.inside i] with x hx
    simp only [Orbitals.localExcess, charge, Set.indicator_apply, Orbitals.occupied,
      Set.mem_ofPred_eq, hx.1, hx.2, cell_occupied hc]
  have hp : 0 < 2*s := by linarith
  rw [hf.sum_integral h.trial.price_integral.1 he, Layer.price, mul_left_comm,
    div_mul_cancel₀ _ (pow_pos hp _).ne']
  rfl

lemma Copies.mass_tiles (h : Copies c s q ψ u) (hw : Skin W A ψ) (hf : Fits s q ψ) :
    (∫ x in covered s q, u.rho x - W.indicator (fun _ => rhoStarConst d) x) =
      Fintype.card ι * massShift c s := by
  have hi : Integrable (W.indicator (fun _ => rhoStarConst d)) volume :=
    (integrable_indicator_iff hw.measurable).mpr (integrableOn_const hw.bounded.measure_lt_top.ne)
  refine hf.sum_integral (g := defectMass c) (h.trial.density_integral.1.sub hi) fun i => ?_
  filter_upwards [h.inside i, ae_restrict_mem ((q i).measurable_box s)] with x hx hx'
  simp only [defectMass, hx.1, Set.indicator_apply, hw.body, hf.flat i x hx', Set.mem_ofPred_eq]

omit [Fintype ι] in
lemma Copies.rim_pointwise (h : Copies c s q ψ u) (hw : Skin W A ψ) :
    ∀ᵐ x ∂volume.restrict (covered s q)ᶜ,
      |u.rho x - W.indicator (fun _ => rhoStarConst d) x| ≤
        A.indicator (fun _ => rhoStarConst d) x ∧
      |u.localExcess x| ≤ A.indicator (fun _ => rhoStarConst d + aCost d) x := by
  have hr := rhoStarConst_pos d
  have ha : 0 < aCost d := exchangeDensity_pos d
  filter_upwards [h.outside] with x hx
  obtain ⟨h0,h1⟩ := hw.range x
  have hm : x ∈ u.occupied ↔ x ∈ W := by
    change 0 < u.rho x ↔ _
    rw [hx.1, hw.body, mul_pos_iff_of_pos_left hr, sq_pos_iff]
    exact ne_iff_lt_or_gt.trans (or_iff_right (not_lt.mpr h0))
  have he : u.localExcess x = rhoStarConst d * ‖fderiv ℝ ψ x‖ ^ 2 +
      aCost d * (W.indicator (fun _ => 1) x - ψ x ^ 2) := by
    simp only [Orbitals.localExcess, hx.1, hx.2, Set.indicator_apply, hm]
    ring
  rw [hx.1, he]
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, indicator_of_mem hxA, indicator_of_mem (hw.sub hxA),
      indicator_of_mem (hw.sub hxA)]
    have hd : ‖fderiv ℝ ψ x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hw.lip
    have hb := pow_le_one₀ h0 h1 (n := 2)
    have hf := pow_le_one₀ (norm_nonneg _) hd (n := 2)
    have hm₁ := mul_nonneg hr.le (sq_nonneg (ψ x))
    have hm₂ := mul_le_mul_of_nonneg_left hb hr.le
    have hf₁ := mul_nonneg hr.le (sq_nonneg ‖fderiv ℝ ψ x‖)
    have hf₂ := mul_le_mul_of_nonneg_left hf hr.le
    have hg₁ := mul_nonneg ha.le (sub_nonneg.mpr hb)
    have hg₂ := mul_nonneg ha.le (sq_nonneg (ψ x))
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  rw [indicator_of_notMem hxA, indicator_of_notMem hxA]
  rcases h0.eq_or_lt with hz | hp
  · have ht : IsLocalMin ψ x := Eventually.of_forall fun y => hz ▸ (hw.range y).1
    have hn : x ∉ W := (hw.body x).not.mpr (not_lt.mpr hz.ge)
    simp [hn, ht.fderiv_eq_zero, ← hz]
  · have ht : ψ x = 1 := h1.eq_or_lt.resolve_right fun hb => hxA (hw.layer x hp hb)
    have hmax : IsLocalMax ψ x := Eventually.of_forall fun y => (hw.range y).2.trans_eq ht.symm
    simp [(hw.body x).mpr hp, ht, hmax.fderiv_eq_zero]

private lemma remainder {f : Space d → ℝ} {b : ℝ} (hw : Skin W A ψ)
    (hi : Integrable f volume)
    (he : ∀ᵐ x ∂volume.restrict (covered s q)ᶜ, |f x| ≤ A.indicator (fun _ => b) x) :
    |(∫ x, f x) - ∫ x in covered s q, f x| ≤ b * volume.real (A \ covered s q) := by
  have hb : Integrable (A.indicator (fun _ => b)) volume :=
    (integrable_indicator_iff hw.meas).mpr
      (integrableOn_const (hw.bounded.subset hw.sub).measure_lt_top.ne)
  rw [← integral_add_compl (measurable_covered s q) hi, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae hi.norm.integrableOn hb.integrableOn he).trans_eq ?_
  rw [setIntegral_indicator hw.meas, setIntegral_const, smul_eq_mul, mul_comm, inter_comm]
  rfl

/-- Exact bulk subtraction. Only the untiled rim is estimated. In particular
the mass correction per tile is fixed once the cell is chosen. -/
theorem Copies.account (h : Copies c s q ψ u) (hc : c.IsCell s) (hs : 1 ≤ s)
    (hw : Skin W A ψ) (hf : Fits s q ψ) :
    |u.trace - rhoStarConst d * volume.real W - Fintype.card ι * massShift c s| ≤
      rhoStarConst d * volume.real (A \ covered s q) ∧
    |u.price - c.price s * (Fintype.card ι * (2*s)^(d.toNat-1))| ≤
      (rhoStarConst d + aCost d) * volume.real (A \ covered s q) := by
  obtain ⟨hi,hm⟩ := h.trial.density_integral
  obtain ⟨he,hp⟩ := h.trial.price_integral
  have hv : Integrable (W.indicator (fun _ => rhoStarConst d)) volume :=
    (integrable_indicator_iff hw.measurable).mpr (integrableOn_const hw.bounded.measure_lt_top.ne)
  have h1 := remainder (q := q) (s := s) (b := rhoStarConst d)
    (f := fun x => u.rho x - W.indicator (fun _ => rhoStarConst d) x) hw (hi.sub hv)
    ((h.rim_pointwise hw).mono fun _ hx => hx.1)
  rw [integral_sub hi hv, integral_indicator hw.measurable, setIntegral_const,
    smul_eq_mul, mul_comm _ (rhoStarConst d), hm, h.mass_tiles hw hf] at h1
  refine ⟨h1, ?_⟩
  rw [← hp, ← h.cost_tiles hc hs hf]
  exact remainder hw he ((h.rim_pointwise hw).mono fun _ hx => hx.2)

end Faces
end RoundDrop
