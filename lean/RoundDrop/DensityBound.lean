-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Regular
public import HubbardRegion.Size.Remove

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F : Tuple d j} {c C : ℝ}

lemma level_nonnegative (hf : Admissible (whole d) F) (e : Fin j → ℝ)
    (he : EigenTuple (whole d) F e) (i : Fin j) : 0 ≤ e i := by
  rw [← Size.level_eigen hf he i]
  exact integral_nonneg (fun x => Size.part_nonneg F i x)

lemma weighted_sum_le (e : Fin j → ℝ) {C : ℝ} (he : ∀ i, |e i| ≤ C)
    (F : Tuple d j) (x : Space d) :
    |∑ i, e i * ‖F.value i x‖ ^ 2| ≤ C * density F x := by
  rw [density, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖F.value i x‖)]
  exact mul_le_mul_of_nonneg_right (he i) (sq_nonneg _)

theorem local_density_bound (hb : Size.Bounds d c C) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
      (∀ᵐ x ∂volume, density F x ≤ K) ∧
      ∀ e : Fin j → ℝ, EigenTuple (whole d) F e → Monotone e →
        ∀ᵐ x ∂volume, |levelDensity F e x| ≤ K * (phase F).indicator (fun _ => 1) x := by
  have hk := kappaConst_pos d
  have ha : 0 < aCost d := exchangeDensity_pos d
  obtain ⟨a,V,_,hv,h⟩ := Size.local_regular hb
  let K := V^2 + ((V + kappaConst d)*V^2 + aCost d)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,fun j hj F hf => ?_⟩
  have hu := (h j hj).1 F hf
  have hd : ∀ᵐ x ∂volume, density F x ≤ V^2 :=
    hu.2.1.mono fun _ h => (Real.sqrt_le_iff.mp h).2
  refine ⟨hd.mono (fun _ h => h.trans (le_add_of_nonneg_right (by positivity))), ?_⟩
  intro e he hm
  have hl := (hu.2.2 e he hm).1
  have he' (i) : |e i - kappaConst d| ≤ V + kappaConst d := by
    rw [abs_le]
    constructor <;> linarith [hl i,level_nonnegative hf.1.1 e he i]
  filter_upwards [hd] with x hx
  by_cases hp : x ∈ phase F
  · rw [levelDensity, Set.indicator_of_mem hp, mul_one, mul_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos ha]
    refine (add_le_add (weighted_sum_le _ he' F x) le_rfl).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hx (add_pos hv hk).le) le_rfl).trans
      (le_add_of_nonneg_left (sq_nonneg V))
  simp [levelDensity,hp,zero_off_phase F hp]

/-- The value of the local density at the constant test gives the
total excess, independently of the chosen ordered eigenbasis. -/
theorem integrated_level {e : Fin j → ℝ} (hf : Minimizes (whole d) F)
    (he : EigenTuple (whole d) F e) :
    (∫ x, levelDensity F e x) = energyAt d j - kappaConst d * j := by
  have hi (i : Fin j) := (tupleL2 hf.1 i).integrable_norm_pow (p := 2) (by decide)
  have ha : Integrable ((phase F).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ (tuple_phase hf.1)).mpr (integrableOn_const hf.1.2.1)
  have hu (i : Fin j) : (∫ x, ‖F.value i x‖^2) = 1 := Direct.unit_mass hf.1.1 i
  have hk : kinetic (whole d) F = ∑ i, e i := by
    rw [Size.level_sum hf.1.1.1]
    exact Finset.sum_congr rfl fun i _ => Size.level_eigen hf.1.1 he i
  have hv := fun (i : Fin j) (_ : i ∈ Finset.univ) => (hi i).const_mul (e i - kappaConst d)
  unfold levelDensity
  rw [integral_add (integrable_finsetSum _ hv) (ha.const_mul (aCost d)),
    integral_finsetSum _ hv, integral_const_mul, integral_indicator₀ (tuple_phase hf.1),
    setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [integral_const_mul, hu, mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energyAt
  rw [← hf.2,energy,hk]
  simp only [whole,measureReal_def,aCost]
  ring

end RoundDrop
