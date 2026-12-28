-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Containment

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

def scaledPhase (F : Tuple d j) (b : Space d) : Set (Space d) :=
  (fun x => stretch d j • x + b) ⁻¹' phase F

def Profile (d : Dim) (E : Set (Space d)) : Prop :=
  MeasurableSet E ∧ volume E = ENNReal.ofReal (rhoStarConst d)⁻¹ ∧ OptimalBalls.perimeter E ≠ ⊤

/-- Isoperimetry and uniqueness up to translation, only at the prescribed volume.
The perimeter here and throughout is total variation of the indicator. -/
def Isoperimetry (d : Dim) : Prop :=
  ∀ E : Set (Space d), Profile d E →
    area d ≤ (OptimalBalls.perimeter E).toReal ∧
    ((OptimalBalls.perimeter E).toReal = area d →
      ∃ y : Space d, E =ᵐ[volume] Metric.ball y (radius d))

/-- Proposition 6.1, as an eventual inequality. -/
def Upper (d : Dim) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, normalized d n ≤ surfaceTerm d + ε

/-- The geometric and total energy conclusions of Proposition 5.2. -/
def LowerProfile (d : Dim) : Prop :=
  ∀ (N : ℕ → ℕ) (F : ∀ i, Tuple d (N i)), Tendsto N atTop atTop →
    (∀ i, 1 ≤ N i) → (∀ i, Minimizes (whole d) (F i)) →
    ∃ (k : ℕ → ℕ) (b : ℕ → Space d) (E : Set (Space d)),
      StrictMono k ∧ Profile d E ∧
      Tendsto (fun i => volume (symmDiff (scaledPhase (F (k i)) (b i)) E)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
        sigma d * (OptimalBalls.perimeter E).toReal ≤ normalized d (N (k i)) + ε

theorem phase_rescale (F : Tuple d j) (b y : Space d) (hj : 1 ≤ j) :
    volume (symmDiff (phase F) (dropBall d j (stretch d j • y + b))) =
      ENNReal.ofReal (j : ℝ) *
        volume (symmDiff (scaledPhase F b) (Metric.ball y (radius d))) := by
  let r := stretch d j
  have hr : 0 < r := stretch_pos d hj
  let A := symmDiff (scaledPhase F b) (Metric.ball y (radius d))
  have hm : symmDiff (phase F) (dropBall d j (r • y + b)) =
      (fun x => x + -b) ⁻¹' ((fun x => r⁻¹ • x) ⁻¹' A) := by
    ext x
    have hB : x ∈ dropBall d j (r • y + b) ↔ r⁻¹ • (x + -b) ∈ Metric.ball y (radius d) := by
      have hsub : r⁻¹ • (x + -b) - y = r⁻¹ • (x - (r • y + b)) := by
        rw [smul_sub, smul_add, smul_add, inv_smul_smul₀ hr.ne', smul_neg]
        abel
      change dist x (r • y + b) < r * radius d ↔ dist (r⁻¹ • (x + -b)) y < radius d
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr]
    have hF : r⁻¹ • (x + -b) ∈ scaledPhase F b ↔ x ∈ phase F := by
      change r • r⁻¹ • (x + -b) + b ∈ phase F ↔ x ∈ phase F
      rw [smul_inv_smul₀ hr.ne', neg_add_cancel_right]
    simp only [Set.mem_preimage, A, Set.mem_symmDiff, hF, hB]
  rw [hm, measure_preimage_add_right, Measure.addHaar_preimage_smul volume (inv_ne_zero hr.ne'),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr _),
    show r ^ d.toNat = (j:ℝ) from scale_pow (Nat.cast_nonneg _) d]

theorem subsequence_test (P : ℕ → Prop)
    (h : ∀ N : ℕ → ℕ, Tendsto N atTop atTop → (∀ i, 1 ≤ N i) → ∃ i, P (N i)) :
    ∀ᶠ n in atTop, P n := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose N hN hbad using fun i => hn (max 1 i)
  have ht : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun i => (le_max_right 1 i).trans (hN i)) tendsto_id
  obtain ⟨i, hi⟩ := h N ht fun i => (le_max_left _ _).trans (hN i)
  exact hbad i hi

theorem profile_energy (hp : 0 < sigma d) (hiso : Isoperimetry d)
    (hl : LowerProfile d) (hu : Upper d) (hmin : ∀ n : ℕ, 1 ≤ n → Attained (whole d) n) :
    TwoTerms d := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh := half_pos he
  have hL : ∀ᶠ n : ℕ in atTop, surfaceTerm d ≤ normalized d n + ε/2 := by
    apply subsequence_test
    intro N ht hn
    choose F hf using fun i => hmin (N i) (hn i)
    obtain ⟨k, _, E, _, hE, _, h⟩ := hl N F ht hn hf
    obtain ⟨i, hi⟩ := (h _ hh).exists
    exact ⟨k i, (mul_le_mul_of_nonneg_left (hiso E hE).1 hp.le).trans hi⟩
  filter_upwards [hL, hu _ hh] with n hn hn'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith


theorem profile_shape (hp : 0 < sigma d) (hiso : Isoperimetry d)
    (hl : LowerProfile d) (hu : Upper d) : PhaseLimit d := by
  intro η hη
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose N hN F hf hbad using fun i => h (max 1 i)
  have ht : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun i => (le_max_right 1 i).trans (hN i)) tendsto_id
  have hn : ∀ i, 1 ≤ N i := fun i => (le_max_left _ _).trans (hN i)
  obtain ⟨k, b, E, hk, hE, hdist, hlow⟩ := hl N F ht hn hf
  have hper : (OptimalBalls.perimeter E).toReal ≤ area d := by
    apply le_of_mul_le_mul_left _ hp
    change sigma d * (OptimalBalls.perimeter E).toReal ≤ surfaceTerm d
    by_contra! hlt
    let ε := (sigma d * (OptimalBalls.perimeter E).toReal - surfaceTerm d) / 3
    have he : 0 < ε := by unfold ε; linarith
    obtain ⟨i, hi, hi'⟩ := ((hlow ε he).and ((ht.comp hk.tendsto_atTop).eventually (hu ε he))).exists
    change normalized d (N (k i)) ≤ surfaceTerm d + ε at hi'
    unfold ε at hi hi'
    linarith
  obtain ⟨y, hy⟩ := (hiso E hE).2 (le_antisymm hper (hiso E hE).1)
  obtain ⟨i, hi⟩ := (hdist.eventually_lt_const (ENNReal.ofReal_pos.mpr hη)).exists
  have hv : volume (symmDiff (scaledPhase (F (k i)) (b i)) (Metric.ball y (radius d))) <
      ENNReal.ofReal η := by
    refine lt_of_eq_of_lt (measure_congr ?_) hi
    filter_upwards [hy] with x hx
    rw [Set.mem_symmDiff, Set.mem_symmDiff, hx]
  apply (hbad (k i) (stretch d (N (k i)) • y + b i)).not_ge
  rw [phase_rescale _ _ _ (hn _), mul_comm η, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hv.le (by positivity)

end RoundDrop
