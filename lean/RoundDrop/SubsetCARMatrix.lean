-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SubsetCARSum

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.CAR

open MeasureTheory HubbardRegion.Orbital HubbardDoping.Body RoundDrop.Number
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {j m : ℕ} {sg : V → V → ℝ}
  {f g : Finset V → ℂ}

/-- The normalization of the ordered state cancels the annihilation
factor exactly. The remaining subset amplitudes form one row of table. -/
lemma delta_slice (x : V) :
    rawAnnihilate V ℂ m (delta x) (state sg (m+1) f) = state sg m (slice sg f x) := by
  refine PiLp.ext fun z => ?_
  rw [rawAnnihilate_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [delta_apply,ite_eq_left rfl,map_one,one_smul]
    change (Real.sqrt ((m:ℝ)+1) : ℂ) * ordered sg (m+1) f (Fin.cons x z) = _
    have hn : (Real.sqrt ((m:ℝ)+1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [ordered_cons,factor,mul_inv_cancel_left₀ hn]
    rfl
  intro y _ hy
  simp [delta_apply,hy]

lemma density_entry (h : Normal sg (m+1) f)
    (hψ : state sg (m+1) f ∈ antisymSector V ℂ (m+1)) (x y : V) :
    (finiteAntisymCARRep V ℂ (m+1)).oneRDM (state sg (m+1) f) hψ (delta y) x =
      corr sg f x y := by
  let ψ : antisymSector V ℂ (m+1) := ⟨state sg (m+1) f,hψ⟩
  rw [← inner_delta_left x, (finiteAntisymCARRep V ℂ (m+1)).isOneRDM_oneRDM hψ]
  change ⟪ψ,oneBodySector V ℂ (m+1) (InnerProductSpace.rankOne ℂ (delta y) (delta x)) ψ⟫_ℂ = _
  rw [← createStep_annihilateStep,createStep,ContinuousLinearMap.adjoint_inner_right]
  change ⟪rawAnnihilate V ℂ m (delta y) (state sg (m+1) f),
    rawAnnihilate V ℂ m (delta x) (state sg (m+1) f)⟫_ℂ = _
  have hf : FixedSize (m+1) f := h.holes
  rw [delta_slice,delta_slice,ordered_inner h.sign (hf.slice x),corr_entry]
  rfl

/-- Matrix equality in the complex convention of the spinless signed
kernel, with no conjugation or change of basis on the one-particle space. -/
theorem density_matrix (h : Normal sg (m+1) f)
    (hψ : state sg (m+1) f ∈ antisymSector V ℂ (m+1)) (v : OneParticle V) :
    ((finiteAntisymCARRep V ℂ (m+1)).oneRDM (state sg (m+1) f) hψ v).ofLp =
      corr sg f *ᵥ v.ofLp := by
  funext x
  conv_lhs => rw [oneParticle_eq_sum_delta v,map_sum,WithLp.ofLp_sum,Finset.sum_apply]
  rw [Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,density_entry h hψ,mul_comm]

end RoundDrop.Positions.CAR
