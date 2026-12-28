-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Lower
import all OptimalBalls.Perimeter

@[expose] public section
noncomputable section
namespace RoundDrop.VarMeasure

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open OptimalBalls Set
variable {d : Dim}
abbrev Test (U : Set (Space d)) := {φ : Space d → Space d //
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1}

def flux (E : Set (Space d)) (φ : Space d → Space d) := ∫ x in E, divergence φ x

def localMass (E U : Set (Space d)) : ℝ≥0∞ := ⨆ φ : Test U, ENNReal.ofReal (flux E φ.1)

variable {E U V : Set (Space d)}

lemma le_mass (E : Set (Space d)) (φ : Test U) :
    ENNReal.ofReal (flux E φ.1) ≤ localMass E U :=
  le_iSup (fun ψ : Test U => ENNReal.ofReal (flux E ψ.1)) φ

lemma monotone_mass (E : Set (Space d)) (hs : U ⊆ V) :
    localMass E U ≤ localMass E V := by
  apply iSup_le
  rintro ⟨φ,hc,hk,ht,hn⟩
  exact le_mass E (U := V) ⟨φ,hc,hk,ht.trans hs,hn⟩

lemma total_mass (E : Set (Space d)) : localMass E univ = perimeter E := by
  refine le_antisymm (iSup_le ?_) (iSup_le ?_)
  · rintro ⟨φ,hc,hk,_,hn⟩
    unfold perimeter
    exact le_iSup_of_le ⟨φ,hc,hk,hn⟩ le_rfl
  · rintro ⟨φ,hc,hk,hn⟩
    exact le_mass E (U := univ) ⟨φ,hc,hk,subset_univ _,hn⟩

lemma flux_add (E : Set (Space d)) (φ : Test U) (ψ : Test V) :
    flux E (φ.1 + ψ.1) = flux E φ.1 + flux E ψ.1 := by
  have he : divergence (φ.1 + ψ.1) = fun x => divergence φ.1 x + divergence ψ.1 x := by
    funext x
    have hφ := φ.2.1.differentiable one_ne_zero x
    have hψ := ψ.2.1.differentiable one_ne_zero x
    simp only [divergence,pd,fderiv_add hφ hψ,add_apply,PiLp.add_apply,
      Finset.sum_add_distrib]
  unfold flux
  rw [he]
  exact integral_add (divergence_facts φ.2.1 φ.2.2.1).1.integrableOn
    (divergence_facts ψ.2.1 ψ.2.2.1).1.integrableOn

lemma superadd (E : Set (Space d)) (h : Disjoint U V) :
    localMass E U + localMass E V ≤ localMass E (U ∪ V) := by
  have : Nonempty (Test U) := ⟨⟨0,contDiff_const,HasCompactSupport.zero,by simp,by simp⟩⟩
  have : Nonempty (Test V) := ⟨⟨0,contDiff_const,HasCompactSupport.zero,by simp,by simp⟩⟩
  unfold localMass
  rw [ENNReal.iSup_add]
  refine iSup_le fun φ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun ψ => ?_
  rcases le_total (flux E φ.1) 0 with hn|hn
  · rw [ENNReal.ofReal_of_nonpos hn,zero_add]
    exact (le_mass E ψ).trans (monotone_mass E subset_union_right)
  rcases le_total (flux E ψ.1) 0 with hm|hm
  · rw [ENNReal.ofReal_of_nonpos hm,add_zero]
    exact (le_mass E φ).trans (monotone_mass E subset_union_left)
  rw [← ENNReal.ofReal_add hn hm,← flux_add E φ ψ]
  refine le_mass E (U := U ∪ V) ⟨φ.1+ψ.1,φ.2.1.add ψ.2.1,φ.2.2.1.add ψ.2.2.1,
    (tsupport_add _ _).trans (union_subset_union φ.2.2.2.1 ψ.2.2.2.1),?_⟩
  intro x
  by_cases hx : x ∈ U
  · have hψ : ψ.1 x = 0 := image_eq_zero_of_notMem_tsupport fun ht =>
      Set.disjoint_left.mp h hx (ψ.2.2.2.1 ht)
    simpa only [Pi.add_apply,hψ,add_zero] using φ.2.2.2.2 x
  have hφ : φ.1 x = 0 := image_eq_zero_of_notMem_tsupport fun ht => hx (φ.2.2.2.1 ht)
  simpa only [Pi.add_apply,hφ,zero_add] using ψ.2.2.2.2 x

end RoundDrop.VarMeasure
