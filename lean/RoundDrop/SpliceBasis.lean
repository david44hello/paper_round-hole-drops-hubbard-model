-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open Filter Topology
open scoped ENNReal InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Module Function

omit [CompleteSpace E] in
lemma countable_ortho [TopologicalSpace.SeparableSpace E] {ι : Type} {b : ι → E}
    (hb : Orthonormal ℂ b) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1/2))
    ?_ (fun _ => Metric.isOpen_ball) (fun i => Metric.nonempty_ball.mpr (by norm_num))
  intro i k hik
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm]
  have hh := norm_sub_sq (𝕜 := ℂ) (b i) (b k)
  rw [hb.norm_eq_one,hb.norm_eq_one,hb.2 hik] at hh
  simp only [map_zero,mul_zero,sub_zero] at hh
  nlinarith [norm_nonneg (b i - b k)]

/-- Keep the zero eigenspace as well, so that all pointwise squared
norms can be computed in this same orthonormal basis. -/
theorem eigenbasis (T : E →L[ℂ] E) (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E), ∀ i, ∃ z : ℂ, T (b i) = z • b i := by
  let V (z : ℂ) := Module.End.eigenspace T.toLinearMap z
  have hclosed (z) : IsClosed (V z : Set E) := by
    change IsClosed (Module.End.eigenspace T.toLinearMap z : Set E)
    infer_instance
  have hcomplete (z : ℂ) : CompleteSpace (V z) := (hclosed z).completeSpace_coe
  choose I b _ using fun z => exists_hilbertBasis ℂ (V z)
  let v : (Σ z, I z) → E := fun i => (b i.1 i.2).val
  have hv : Orthonormal ℂ v := hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (v_family := fun z => ⇑(b z)) (fun z => (b z).orthonormal)
  let W := Submodule.span ℂ (Set.range v)
  have hw : (⨆ z, V z) ≤ W.topologicalClosure := by
    refine iSup_le fun z => ?_
    intro x hx
    let u : V z := ⟨x,hx⟩
    have h := ((V z).subtypeL.hasSum ((b z).hasSum_repr u))
    exact W.isClosed_topologicalClosure.mem_of_tendsto h (Eventually.of_forall fun S =>
      W.le_topologicalClosure (Submodule.sum_mem _ fun i _ => by
        simp only [map_smul]
        exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self (f := v) ⟨z,i⟩))))
  have hbot : Wᗮ = ⊥ := by
    rw [← W.orthogonal_closure]
    exact eq_bot_iff.mpr ((Submodule.orthogonal_le hw).trans_eq
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs))
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot hv hbot,fun i => ⟨i.1,?_⟩⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property

/-- Pad by zero for a finite-dimensional coefficient space. -/
structure Axes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  vec : ℕ → E
  length : ∀ i, ‖vec i‖ ≤ 1
  perp : ∀ i k, i ≠ k → ⟪vec i,vec k⟫_ℂ = 0
  parseval : ∀ v, HasSum (fun i => ‖⟪vec i,v⟫_ℂ‖^2) (‖v‖^2)

omit [CompleteSpace E] in
lemma basis_sq {ι : Type} (b : HilbertBasis ι ℂ E) (v : E) :
    HasSum (fun i => ‖⟪b i,v⟫_ℂ‖^2) (‖v‖^2) := by
  have h := (lp.memℓp (b.repr v)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr v)
  have hs := h.hasSum
  rw [← he] at hs
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using hs

theorem diagonal_axes [TopologicalSpace.SeparableSpace E] (T : E →L[ℂ] E)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ b : Axes E, ∀ i, ∃ z : ℂ, T (b.vec i) = z • b.vec i := by
  classical
  obtain ⟨ι,b,hb⟩ := eigenbasis T hc hs
  have : Countable ι := countable_ortho b.orthonormal
  obtain ⟨k,hk⟩ := exists_injective_nat ι
  let e : ℕ → E := extend k b 0
  have he (i) : e (k i) = b i := hk.extend_apply _ _ _
  have hz (n) (hn : n ∉ Set.range k) : e n = 0 := extend_apply' _ _ _ hn
  refine ⟨⟨e, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    by_cases h : n ∈ Set.range k
    · obtain ⟨i,rfl⟩ := h
      exact (he i ▸ b.orthonormal.norm_eq_one i).le
    simp [hz n h]
  · intro n m h
    by_cases hn : n ∈ Set.range k
    · by_cases hm : m ∈ Set.range k
      · obtain ⟨i,rfl⟩ := hn
        obtain ⟨j,rfl⟩ := hm
        rw [he,he,b.orthonormal.2 (fun he => h (congrArg k he))]
      simp [hz m hm]
    simp [hz n hn]
  · intro v
    rw [← hk.hasSum_iff (fun n hn => by simp [hz n hn])]
    simpa only [Function.comp_def,he] using basis_sq b v
  · intro n
    change ∃ z : ℂ, T (e n) = z • e n
    by_cases hn : n ∈ Set.range k
    · obtain ⟨i,rfl⟩ := hn
      rw [he]
      exact hb i
    exact ⟨0,by simp [hz n hn]⟩

end RoundDrop.Splice
