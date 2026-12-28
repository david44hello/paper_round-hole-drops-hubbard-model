-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostLimit
public import RoundDrop.TiltCostCells

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open HubbardRegion.Discrete

variable {j : ℕ} {u : Orbitals d} {S : Finset ℕ}

abbrev Fibre (j : ℕ) := Direction × (Fin j → Spinor)

/-- Retain the spin even if each selected vector is zero. -/
def fibres (j : ℕ) : Set (Fibre j) :=
  {0} ∪ {p | ‖p.1‖ = 1 ∧ ∀ i, pauliProject p.1 (p.2 i) = p.2 i}

lemma closed_fibres (j : ℕ) : IsClosed (fibres j) := by
  have h (i : Fin j) : Continuous (fun p : Fibre j => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  refine isClosed_singleton.union ?_
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_eq continuous_fst.norm continuous_const).inter (isClosed_iInter fun i => ?_)
  have hc : Continuous (fun p : Fibre j => (p.1,p.2 i)) := continuous_fst.prodMk (h i)
  have hp := Smooth.proj_smooth.continuous.comp hc
  simp only [Function.comp_def] at hp
  exact isClosed_eq hp (h i)

def stack (u : Orbitals d) (S : Finset ℕ) (x : Space d) : Fibre S.card :=
  (u.magnet x,fun i => u.G (index S i) x)

lemma stack_mem (hu : u.IsState) (S : Finset ℕ) : MemLp (stack u S) 2 volume :=
  memLp_prod_iff.mpr ⟨hu.magnet_bound,memLp_pi_iff.mpr fun _ => (hu.h1 _).1⟩

lemma stack_range (hu : u.IsState) (hS : ∀ i ∈ S, 0 < u.ν i) :
    ∀ᵐ x ∂volume, stack u S x ∈ fibres S.card := by
  have h : ∀ᵐ x ∂volume, ∀ i : Fin S.card,
      u.P x (u.G (index S i) x) = u.G (index S i) x :=
    ae_all_iff.mpr fun i => hu.aligned _ (hS _ (S.equivFin.symm i).property)
  filter_upwards [h,hu.unit] with x hx he
  by_cases ho : x ∈ u.occupied
  · right
    exact ⟨by simp [stack,Orbitals.magnet,ho,he ho],
      fun i => by simpa [stack,Orbitals.magnet,ho,Orbitals.P] using hx i⟩
  left
  apply Prod.ext
  · simp [stack,Orbitals.magnet,ho]
  funext i
  exact (hx i).symm.trans (by simp [Orbitals.P,ho])

/-- Mesh data before global normalization. Magnitudes here are physical
point values, with no factor from the volume of a cell. -/
structure Texture (d : Dim) (j : ℕ) where
  Ω : Finset (Site d)
  m : Site d → Direction
  b : Fin j → Site d → Spinor
  unit : ∀ x ∈ Ω, ‖m x‖ = 1
  aligned : ∀ i x, x ∈ Ω → pauliProject (m x) (b i x) = b i x
  empty : Off Ω m
  off : ∀ i, Off Ω (b i)

namespace Texture
variable (T : Texture d j)

def values (R : ℝ) (i : Fin j) := T.b i ∘ locate d R
def spin (R : ℝ) := T.m ∘ locate d R

lemma values_mem {R : ℝ} (hr : 0 < R) (i : Fin j) : MemLp (T.values R i) 2 volume :=
  (mesh_whole d hr).mem (T.off i) _

lemma spin_mem {R : ℝ} (hr : 0 < R) : MemLp (T.spin R) 2 volume :=
  (mesh_whole d hr).mem T.empty _

lemma of_cells {A : Finset (Site d)} {v : Site d → Fibre j}
    (ho : Off A v) (hv : ∀ z, v z ∈ fibres j) :
    ∃ T : Texture d j, T.m = (fun z => (v z).1) ∧ T.b = (fun i z => (v z).2 i) := by
  classical
  let Ω := A.filter fun x => v x ≠ 0
  have hzero (x) (hx : x ∉ Ω) : v x = 0 := by
    by_cases hh : x ∈ A
    · exact not_ne_iff.mp (fun hn => hx (Finset.mem_filter.mpr ⟨hh,hn⟩))
    exact ho x hh
  have hgood (x) (hx : x ∈ Ω) :
      ‖(v x).1‖ = 1 ∧ ∀ i, pauliProject (v x).1 ((v x).2 i) = (v x).2 i :=
    (hv x).resolve_left (Finset.mem_filter.mp hx).2
  exact ⟨⟨Ω,_,_,fun x hx => (hgood x hx).1,fun i x hx => (hgood x hx).2 i,
    fun x hx => by simp [hzero x hx],fun i x hx => by simp [hzero x hx]⟩,rfl,rfl⟩

end Texture

lemma textures (hu : u.IsState) (hS : ∀ i ∈ S, 0 < u.ν i) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, ∀ R ≥ B, 0 < R → ∃ T : Texture d S.card,
      lpNorm (T.spin R - u.magnet) 2 volume ≤ η ∧
      ∀ i, lpNorm (T.values R i - u.G (index S i)) 2 volume ≤ η := by
  obtain ⟨B,hB⟩ := cells (closed_fibres S.card) (Or.inl rfl) (stack_mem hu S)
    (stack_range hu hS) hη
  refine ⟨B,fun R hR hr => ?_⟩
  obtain ⟨A,v,ho,hv,he⟩ := hB R hR hr
  obtain ⟨T,hm,hb⟩ := Texture.of_cells ho hv
  have hi : MemLp (v ∘ locate d R - stack u S) 2 volume :=
    (show MemLp (v ∘ locate d R) 2 volume from (mesh_whole d hr).mem ho _).sub
      (stack_mem hu S)
  refine ⟨T,(lp_mono ((T.spin_mem hr).sub hu.magnet_bound) hi ?_).trans he,
    fun i => (lp_mono ((T.values_mem hr i).sub (hu.h1 _).1) hi ?_).trans he⟩
  · filter_upwards with x
    rw [Prod.norm_def]
    exact (show ‖_‖ ≤ _ by rw [Texture.spin,hm]; exact le_max_left _ _)
  filter_upwards with x
  rw [Prod.norm_def,Texture.values,hb]
  exact (norm_le_pi_norm ((v (locate d R x)).2 - (stack u S x).2) i).trans
    (le_max_right _ _)

end RoundDrop.TiltCost
