-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityRow

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

set_option maxHeartbeats 850000

variable {d : Dim} {n : ℕ} {B : Set (Space d)}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma span_basis (v : Fin n → E) :
    ∃ m : ℕ, ∃ b : Fin m → E, Orthonormal ℂ b ∧
      ∀ i, ‖v i‖^2 = ∑ k, ‖⟪b k,v i⟫_ℂ‖^2 := by
  let V := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite _ (Set.finite_range v)
  let b := stdOrthonormalBasis ℂ V
  refine ⟨_,_, b.orthonormal.comp_linearIsometry V.subtypeₗᵢ,fun i => ?_⟩
  let w : V := ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  change ‖w‖^2 = ∑ k, ‖⟪b k,w⟫_ℂ‖^2
  simpa only [OrthonormalBasis.repr_apply_apply,LinearIsometryEquiv.norm_map] using
    EuclideanSpace.norm_sq_eq (b.repr w)

lemma coordinate_bound {e : Fin n → Wave d} (ho : Orthonormal ℂ e)
    (hB : MeasurableSet B) {z : Spinor} (hz : ‖z‖ = 1) {K : Space d → E}
    (hk : MemLp K 2 (volume.restrict B)) (b : E) :
    (∑ i, ‖⟪b,∫ x in B, ⟪z,e i x⟫_ℂ • K x⟫_ℂ‖^2) ≤ ∫ x in B, ‖⟪K x,b⟫_ℂ‖^2 := by
  let q := B.indicator (fun x => ⟪K x,b⟫_ℂ • z)
  have hq : MemLp q 2 volume :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).mpr
      ((hk.inner_const (𝕜 := ℂ) b).smul (memLp_top_const z))
  have hp (i) : ⟪b,∫ x in B, ⟪z,e i x⟫_ℂ • K x⟫_ℂ = ⟪hq.toLp q,e i⟫_ℂ := by
    have hi : Integrable (fun x => ⟪z,e i x⟫_ℂ • K x) (volume.restrict B) :=
      memLp_one_iff_integrable.mp (((Lp.memLp (e i)).restrict B).const_inner (𝕜 := ℂ) z |>.smul hk)
    rw [← integral_inner hi, ← integral_indicator hB,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq.coeFn_toLp] with x hx
    rw [hx]
    by_cases hm : x ∈ B
    · simp only [q, Set.indicator_of_mem hm,inner_smul_right,inner_smul_left,inner_conj_symm,mul_comm]
    simp [q,hm]
  simp_rw [hp, norm_inner_symm (hq.toLp q)]
  refine (ho.sum_inner_products_le (x := hq.toLp q) (s := Finset.univ)).trans_eq ?_
  rw [wave_norm hq.coeFn_toLp, ← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ B <;> simp [q,hx,norm_smul,hz]

/-- Hilbert-Schmidt Bessel inequality for a spin channel. The test rank
does not enter the bound. -/
theorem kernel_trace {e : Fin n → Wave d} (ho : Orthonormal ℂ e)
    (hB : MeasurableSet B) {z : Spinor} (hz : ‖z‖ = 1) {K : Space d → E}
    (hk : MemLp K 2 (volume.restrict B)) :
    (∑ i, ‖∫ x in B, ⟪z,e i x⟫_ℂ • K x‖^2) ≤ ∫ x in B, ‖K x‖^2 := by
  obtain ⟨m,b,hb,he⟩ := span_basis (fun i => ∫ x in B, ⟪z,e i x⟫_ℂ • K x)
  simp_rw [he]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun k _ => coordinate_bound ho hB hz hk (b k))).trans ?_
  have hi (k) (_ : k ∈ Finset.univ) :=
    (hk.inner_const (𝕜 := ℂ) (b k)).integrable_norm_pow (p := 2) (by decide)
  rw [← integral_finsetSum _ hi]
  apply integral_mono (integrable_finsetSum _ hi) (hk.integrable_norm_pow (p := 2) (by decide))
  intro x
  simp_rw [norm_inner_symm (K x)]
  exact hb.sum_inner_products_le (x := K x) (s := Finset.univ)

end Rigidity
end RoundDrop
