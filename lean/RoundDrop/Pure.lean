-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Lower
public import RoundDrop.Hot
public import HubbardRegion.Smooth.Retract
public import HubbardRegion.Existence.Bounds

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Ortho HubbardRegion.Smooth
variable {d : Dim} {j : ℕ} {F : Tuple d j}

def pureState (F : Tuple d j) : Orbitals d where
  ν n := if n < j then 1 else 0
  G n := if h : n < j then F.value ⟨n,h⟩ else 0
  grad n := if h : n < j then F.grad ⟨n,h⟩ else 0
  spin x := polar (fun i => F.value i x)

@[simp] theorem pure_value (F : Tuple d j) (i : Fin j) :
    (pureState F).G i.val = F.value i := by simp [pureState]

@[simp] theorem pure_grad (F : Tuple d j) (i : Fin j) :
    (pureState F).grad i.val = F.grad i := by simp [pureState]

theorem pure_sum (F : Tuple d j) (f : ℕ → ℝ) :
    (∑' n, (pureState F).ν n * f n) = ∑ i : Fin j, f i.val := by
  have ht : ∀ n ∉ Finset.range j, (pureState F).ν n * f n = 0 := by
    intro n hn
    simp [pureState, Finset.mem_range.mpr.mt hn]
  rw [tsum_eq_sum ht, Finset.sum_range]
  simp [pureState]

@[simp] theorem pure_rho (F : Tuple d j) : (pureState F).rho = density F := by
  funext x
  simp only [Orbitals.rho, pure_sum, pure_value, density]

@[simp] theorem pure_region (F : Tuple d j) : (pureState F).occupied = phase F := by
  rw [Orbitals.occupied, pure_rho]
  rfl

theorem pure_project (hf : Competitor (whole d) F) :
    ∀ᵐ x ∂volume, (pureState F).P x = project F x := by
  filter_upwards [hf.1.2.2] with x hx
  funext v
  rw [Orbitals.P, pure_region]
  by_cases hs : x ∈ phase F
  · rw [ite_eq_left hs]
    exact congrFun (retract_line hs hx).2.2 v
  simp [hs,project,zero_off_phase F hs]

lemma pure_magnet (hf : Competitor (whole d) F) :
    AEStronglyMeasurable (pureState F).magnet volume := by
  unfold Orbitals.magnet
  rw [pure_region]
  apply AEMeasurable.aestronglyMeasurable
  apply (aemeasurable_indicator_iff₀ (tuple_phase hf)).mpr
  have hm : AEMeasurable (fun x => moment (fun i => F.value i x)) volume :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      bloch_smooth.continuous.measurable.comp_aemeasurable (tupleL2 hf i).aestronglyMeasurable.aemeasurable
  exact (hm.norm.inv.smul hm).restrict

theorem pure_represents (hf : Competitor (whole d) F)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂volume, density F x ≤ C)
    (hc : ∃ R : ℝ, ∀ᵐ x ∂volume, x ∈ phase F → ‖x‖ ≤ R) :
    Represents F (pureState F) := by
  refine ⟨?_, fun _ => rfl, fun i => ⟨pure_value F i, pure_grad F i⟩, pure_project hf⟩
  constructor
  · intro i
    simp only [pureState]
    split <;> simp
  · intro i
    by_cases h : i < j
    · simpa [pureState,h] using hf.1.1 ⟨i,h⟩
    simp only [pureState, dite_eq_right h]
    refine ⟨MemLp.zero, fun a => ⟨MemLp.zero, locallyIntegrable_zero, locallyIntegrable_zero, ?_⟩⟩
    intros
    simp
  · intro i k hi hk
    have hi' : i < j := by by_contra hn; simp [pureState,hn] at hi
    have hk' : k < j := by by_contra hn; simp [pureState,hn] at hk
    have he := congrFun (congrFun hf.1.2.1 (⟨i,hi'⟩ : Fin j)) ⟨k,hk'⟩
    simpa [gram,whole,pureState,hi',hk',Matrix.one_apply] using he
  · apply summable_of_ne_finset_zero (s := Finset.range j)
    intro i hi
    simp [Orbitals.traceH1,pureState,Finset.mem_range.mpr.mt hi]
  · simpa only [pure_rho] using hb
  · simpa only [pure_region] using hc
  · exact pure_magnet hf
  · rw [pure_region]
    filter_upwards [hf.1.2.2] with x hx
    exact fun hs => polar_unit (retract_line hs hx).1
  · intro n hn
    have hi : n < j := by by_contra hw; simp [pureState,hw] at hn
    let i : Fin j := ⟨n,hi⟩
    filter_upwards [pure_project hf, hf.1.2.2] with x hproj hx
    rw [hproj, show (pureState F).G n = F.value i from pure_value F i]
    by_cases hs : x ∈ phase F
    · exact Variation.fixes hs hx i
    simp [project,zero_off_phase F hs]

theorem pure_kinetic (hf : Competitor (whole d) F) :
    (pureState F).kineticAt =ᵐ[volume] kineticDensity F := by
  filter_upwards [pure_project hf] with x hx
  simp only [Orbitals.kineticAt, pure_sum, pure_grad, hx, kineticDensity]

theorem pure_excess (hf : Minimizes (whole d) F) :
    (pureState F).excess = energyAt d j - kappaConst d * j := by
  have ht : Integrable (pureState F).kineticAt volume :=
    (show Integrable (kineticDensity F) volume from integrable_cost hf.1.1.1).congr
      (pure_kinetic hf.1).symm
  have hc : Integrable ((phase F).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ (tuple_phase hf.1)).mpr (integrableOn_const hf.1.2.1)
  have hk := Direct.kinetic_eq Closure.chart_whole hf.1.1.1
  rw [Orbitals.excess]
  simp only [Orbitals.localExcess, pure_rho, pure_region]
  rw [integral_add (f := fun x => (pureState F).kineticAt x - kappaConst d * density F x)
      (ht.sub ((tuple_integrable hf.1).const_mul _)) (hc.const_mul (aCost d)),
    integral_sub ht ((tuple_integrable hf.1).const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator₀ (tuple_phase hf.1), setIntegral_const, smul_eq_mul, mul_one,
    mass_tuple hf.1, integral_congr_ae (pure_kinetic hf.1)]
  unfold energyAt
  rw [← hf.2, energy, hk]
  simp only [aCost,whole,measureReal_def]
  ring

end RoundDrop
