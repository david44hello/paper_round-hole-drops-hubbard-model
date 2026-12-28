-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Tail
public import RoundDrop.SpinTrace
public import RoundDrop.Shape
public import RoundDrop.Bulk

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
open scoped FourierTransform

variable {d : Dim} {j : ℕ}

def FiniteHeat (F : Tuple d j) : Prop :=
  ∀ i, Integrable (fun ξ => max (OptimalBalls.kin ξ - kappaConst d) 0 * ‖𝓕 (F.value i) ξ‖^2) volume

def HighBound (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
    FiniteHeat F ∧ (∑ i, hotEnergy (F.value i)) ≤ C * surfaceScale d j

def DensityVolume (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
    rhoStarConst d * volume.real (phase F) ≤ j + C * surfaceScale d j

def tailDensity (F : Tuple d j) (t : ℝ) (x : Space d) :=
  ∑ i, ‖F.value i x - partialWave (kappaConst d + t) (F.value i) x‖^2

lemma mass_tuple {F : Tuple d j} (hf : Competitor (whole d) F) :
    (∫ x, density F x) = j := by
  unfold density
  rw [integral_finsetSum _ (fun i _ => (tupleL2 hf i).integrable_norm_pow (p := 2) (by decide))]
  have hu (i : Fin j) : (∫ x, ‖F.value i x‖ ^ 2) = 1 := by
    rw [← wave_norm (tupleL2 hf i).coeFn_toLp, (tupleOrtho hf).1 i, one_pow]
  simp [hu]

lemma tail_int {F : Tuple d j} (hf : Competitor (whole d) F) {t : ℝ} (ht : 0 < t)
    (he : FiniteHeat F) :
    Integrable (tailDensity F t) volume ∧
      t * (∫ x, tailDensity F t x) ≤ ∑ i, hotEnergy (F.value i) := by
  have hi (i : Fin j) : Integrable
      (fun x => ‖F.value i x - partialWave (kappaConst d + t) (F.value i) x‖^2) volume :=
    (partial_error (add_pos (kappaConst_pos d) ht) (tupleL1 hf i) (tupleL2 hf i)).1.integrable_norm_pow
      (p := 2) (by decide)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold tailDensity
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => partial_estimate ht (tupleL1 hf i) (tupleL2 hf i) (he i)

lemma density_tolerance (d : Dim) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧
      (1+t) * fermiDensity d (kappaConst d + t) ≤ rhoStarConst d + η := by
  have hc : ContinuousAt (fun t => (1+t) * fermiDensity d (kappaConst d + t)) 0 := by
    have hd := dim_toReal_pos d
    have hc : Continuous (fun t : ℝ => kappaConst d + t) := continuous_const.add continuous_id
    exact ((continuous_const.add continuous_id).mul
      (continuous_const.mul (hc.rpow_const (p := d.toReal/2) (fun _ => Or.inr (by positivity))))).continuousAt
  have h : ∀ᶠ t : ℝ in 𝓝 0, (1+t) * fermiDensity d (kappaConst d + t) < rhoStarConst d + η :=
    hc.eventually (gt_mem_nhds (by simpa [rhoStarConst] using hη))
  obtain ⟨t, ht, hu⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _))).exists
  exact ⟨t,ht,hu.le⟩

end RoundDrop
