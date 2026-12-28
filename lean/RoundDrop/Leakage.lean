-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Defect
public import RoundDrop.Recovery

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Ortho HubbardRegion.Smooth
variable {d : Dim} {j : ℕ} {F : Tuple d j}

/-- The translation in the local spin defect preserves product measure. -/
lemma spin_difference {u : Orbitals d} (hm : MemLp u.magnet 2 volume) :
    Integrable u.D₃ volume := by
  let Q := {z : Space d | ∀ i, |z i| ≤ 1}
  let ν := (volume : Measure (Space d)).restrict Q
  have hb : Q ⊆ Metric.closedBall (0:Space d) (Real.sqrt d.toNat) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _),
      EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d.toNat, (1:ℝ) := Finset.sum_le_sum fun i _ =>
        by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (hz i) (n := 2)
      _ = _ := by simp
  have hν : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact (measure_mono hb).trans_lt measure_closedBall_lt_top⟩
  have h1 := hm.comp_fst ν
  have h2 := h1.comp_measurePreserving (measurePreserving_add_prod volume ν)
  exact ((h2.sub h1).integrable_norm_pow (p := 2) (by decide)).integral_prod_left

lemma pure_spin_bound (hf : Competitor (whole d) F) :
    MemLp (pureState F).magnet 2 volume := by
  have hm := tuple_phase hf
  have hc : MemLp ((phase F).indicator (fun _ => (1:ℝ))) 2 volume := by
    have hv : IsFiniteMeasure (volume.restrict (phase F)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hf.2.1.lt_top⟩
    exact (memLp_indicator_iff_restrict hm).mpr (memLp_const 1)
  refine hc.mono' (pure_magnet hf) ?_
  filter_upwards [hf.1.2.2] with x hx
  rw [Orbitals.magnet,pure_region]
  by_cases ho : x ∈ phase F
  · rw [Set.indicator_of_mem ho, Set.indicator_of_mem ho]
    exact (polar_unit (retract_line ho hx).1).le
  simp [ho]

lemma pure_angular (hf : Competitor (whole d) F) :
    Integrable (pureState F).D₂ volume := by
  have h (i : Fin j) (a : Fin d.toNat) : MemLp (F.grad i a) 2 volume :=
    ((hf.1.1 i).2 a).1
  have hp (i : Fin j) (a : Fin d.toNat) :
      MemLp (fun x => (pureState F).P x (F.grad i a x)) 2 volume := by
    refine (tupleProjectedLp hf _ (h i a)).ae_eq ?_
    filter_upwards [pure_project hf] with x hx
    rw [hx]
  simp only [show (pureState F).D₂ = fun x => ∑ i : Fin j, ∑ a,
      ‖F.grad i a x - (pureState F).P x (F.grad i a x)‖ ^ 2 by
        funext x; simp only [Orbitals.D₂, pure_sum, pure_grad]]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    ((h i a).sub (hp i a)).integrable_norm_pow (p := 2) (by decide)

theorem heat_lower (hf : Competitor (whole d) F) (hh : FiniteHeat F) :
    (∑ i, hotEnergy (F.value i)) ≤ (pureState F).defect Set.univ := by
  obtain ⟨hi, hl⟩ := thermal_lower hf hh
  have h₂ := pure_angular hf
  have h₃ := spin_difference (pure_spin_bound hf)
  let u := pureState F
  have hpos2 : 0 ≤ ∫ x, u.D₂ x := by
    apply integral_nonneg
    intro x
    simp only [u, Orbitals.D₂, pure_sum]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos3 : 0 ≤ ∫ x, u.D₃ x := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  rw [Orbitals.defect, setIntegral_univ]
  change _ ≤ ∫ x, u.D₁ x + u.D₂ x + u.D₃ x
  rw [integral_add (f := fun x => u.D₁ x + u.D₂ x) (hi.add h₂) h₃, integral_add hi h₂]
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hl hpos2) hpos3

def RegularStates (d : Dim) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
    (pureState F).IsState ∧ FiniteHeat F

theorem heat_of_excess (hreg : RegularStates d) (hb : SurfaceOrder d)
    (hx : ExcessBound d) : HighBound d := by
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨c,hc,hx⟩ := hx
  refine ⟨C/c, div_pos hC hc, fun j hj F hf => ?_⟩
  obtain ⟨hs,hh⟩ := hreg j hj F hf
  refine ⟨hh,(heat_lower hf.1 hh).trans ?_⟩
  have hl := hx _ hs
  rw [pure_excess hf] at hl
  rw [div_mul_eq_mul_div,le_div_iff₀' hc]
  linarith only [hl,(hb j hj).2]

theorem density_of_excess (hreg : RegularStates d) (hb : SurfaceOrder d)
    (hv : DensityVolume d) (hx : ExcessBound d) : UniformDensity d :=
  uniform_of_heat (heat_of_excess hreg hb hx) hv

end RoundDrop
