-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# One-particle Hilbert-space operator calculus for Lemma 7.2

Basic operator identities, Loewner order estimates for positive contractions and star projections,
rank-`j` orthogonal projections, and basis-independent finite-rank trace pairing `Tr(P X)` on an
arbitrary complex Hilbert space `H`.
-/

@[expose] public section

noncomputable section

namespace RoundDrop.Number

open scoped BigOperators InnerProductSpace ComplexOrder

section StarOrderMonotone

/-- Any unital `⋆`-algebra homomorphism between `StarOrderedRing`s is monotone. -/
lemma starAlgHom_mono {A B : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]
    [Algebra ℂ A] [Ring B] [StarRing B] [PartialOrder B] [StarOrderedRing B] [Algebra ℂ B]
    [IsOrderedAddMonoid B] (Φ : A →⋆ₐ[ℂ] B) {x y : A} (h : x ≤ y) : Φ x ≤ Φ y := by
  have hclosure : ∀ d : A,
      d ∈ AddSubmonoid.closure (Set.range fun s : A => star s * s) → 0 ≤ Φ d := by
    intro d hd
    rw [StarOrderedRing.nonneg_iff]
    induction hd using AddSubmonoid.closure_induction with
    | mem z hz =>
      rcases hz with ⟨s, rfl⟩
      rw [map_mul, map_star]
      exact AddSubmonoid.subset_closure ⟨Φ s, rfl⟩
    | zero =>
      rw [map_zero]
      exact AddSubmonoid.zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact AddSubmonoid.add_mem _ ha hb
  have h0 : y - x ∈ AddSubmonoid.closure (Set.range fun s : A => star s * s) :=
    StarOrderedRing.nonneg_iff.mp (sub_nonneg.mpr h)
  have hΦ : 0 ≤ Φ (y - x) := hclosure (y - x) h0
  rw [map_sub] at hΦ
  exact sub_nonneg.mp hΦ

end StarOrderMonotone

section OneParticleOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator `T` on `H` is a positive contraction when `0 ≤ T` and `T ≤ 1`
in the Loewner partial order on `H →L[ℂ] H`. -/
def IsPosContraction (T : H →L[ℂ] H) : Prop :=
  0 ≤ T ∧ T ≤ 1

omit [CompleteSpace H] in
lemma IsPosContraction.nonneg {T : H →L[ℂ] H} (hT : IsPosContraction T) : 0 ≤ T := hT.1

omit [CompleteSpace H] in
lemma IsPosContraction.le_one {T : H →L[ℂ] H} (hT : IsPosContraction T) : T ≤ 1 := hT.2

omit [CompleteSpace H] in
lemma IsPosContraction.isPositive {T : H →L[ℂ] H} (hT : IsPosContraction T) :
    T.IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp hT.1

omit [CompleteSpace H] in
lemma IsPosContraction.one_sub_isPositive {T : H →L[ℂ] H} (hT : IsPosContraction T) :
    (1 - T).IsPositive :=
  ContinuousLinearMap.le_def.mp hT.2

lemma IsPosContraction.isSelfAdjoint {T : H →L[ℂ] H} (hT : IsPosContraction T) :
    IsSelfAdjoint T :=
  hT.isPositive.isSelfAdjoint

lemma IsPosContraction.star_eq {T : H →L[ℂ] H} (hT : IsPosContraction T) :
    star T = T :=
  hT.isSelfAdjoint

lemma IsPosContraction.adjoint_eq {T : H →L[ℂ] H} (hT : IsPosContraction T) :
    T.adjoint = T :=
  hT.isSelfAdjoint

private lemma isSelfAdjoint_one_sub {T : H →L[ℂ] H} (hSA : IsSelfAdjoint T) :
    IsSelfAdjoint (1 - T) := by
  change star (1 - T) = 1 - T
  rw [star_sub, star_one]
  have h : star T = T := hSA
  rw [h]

/-- Characterization of positive contractions in terms of self-adjointness and numerical range. -/
lemma isPosContraction_iff (T : H →L[ℂ] H) :
    IsPosContraction T ↔
      IsSelfAdjoint T ∧ ∀ u : H, 0 ≤ RCLike.re ⟪u, T u⟫_ℂ ∧ RCLike.re ⟪u, T u⟫_ℂ ≤ ‖u‖ ^ 2 := by
  constructor
  · intro hT
    refine ⟨hT.isSelfAdjoint, fun u => ⟨hT.isPositive.re_inner_nonneg_right u, ?_⟩⟩
    have h1 : 0 ≤ RCLike.re ⟪u, (1 - T) u⟫_ℂ := hT.one_sub_isPositive.re_inner_nonneg_right u
    have h2 : RCLike.re ⟪u, (1 - T) u⟫_ℂ = ‖u‖ ^ 2 - RCLike.re ⟪u, T u⟫_ℂ := by
      rw [sub_apply, one_apply_eq_self, inner_sub_right,
        map_sub, inner_self_eq_norm_sq]
    linarith
  · rintro ⟨hSA, hnum⟩
    have hpos : T.IsPositive := by
      rw [ContinuousLinearMap.isPositive_def']
      refine ⟨hSA, fun u => ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm]
      exact (hnum u).1
    have h1pos : (1 - T).IsPositive := by
      rw [ContinuousLinearMap.isPositive_def']
      refine ⟨isSelfAdjoint_one_sub hSA, fun u => ?_⟩
      rw [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm, sub_apply,
        one_apply_eq_self, inner_sub_right, map_sub, inner_self_eq_norm_sq]
      linarith [(hnum u).2]
    exact ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos,
      ContinuousLinearMap.le_def.mpr h1pos⟩

/-- For a positive contraction `T`, `T² ≤ T`, derived algebraically from
`T - T² = (1 - T) T (1 - T) + T (1 - T) T`. -/
lemma IsPosContraction.mul_self_le_self {T : H →L[ℂ] H} (hT : IsPosContraction T) :
    T * T ≤ T := by
  rw [ContinuousLinearMap.le_def]
  have hid : T - T * T =
      (1 - T).adjoint ∘L T ∘L (1 - T) + T.adjoint ∘L (1 - T) ∘L T := by
    have h1 : (1 - T).adjoint = 1 - T := isSelfAdjoint_one_sub hT.isSelfAdjoint
    have h2 : T.adjoint = T := hT.adjoint_eq
    rw [h1, h2]
    change T - T * T = (1 - T) * T * (1 - T) + T * (1 - T) * T
    noncomm_ring
  rw [hid]
  exact (hT.isPositive.adjoint_conj (1 - T)).add (hT.one_sub_isPositive.adjoint_conj T)

lemma IsPosContraction.mul_self_le_one {T : H →L[ℂ] H} (hT : IsPosContraction T) :
    T * T ≤ 1 :=
  hT.mul_self_le_self.trans hT.le_one

lemma IsPosContraction.norm_apply_sq_le {T : H →L[ℂ] H} (hT : IsPosContraction T) (u : H) :
    ‖T u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h1 : 0 ≤ RCLike.re ⟪u, (1 - T * T) u⟫_ℂ :=
    (ContinuousLinearMap.le_def.mp hT.mul_self_le_one).re_inner_nonneg_right u
  have h2 : ⟪u, (T * T) u⟫_ℂ = ⟪T u, T u⟫_ℂ := by
    change ⟪u, T (T u)⟫_ℂ = ⟪T u, T u⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq]
  rw [sub_apply, one_apply_eq_self, inner_sub_right,
    map_sub, inner_self_eq_norm_sq, h2, inner_self_eq_norm_sq] at h1
  linarith

lemma IsPosContraction.norm_apply_le {T : H →L[ℂ] H} (hT : IsPosContraction T) (u : H) :
    ‖T u‖ ≤ ‖u‖ := by
  have h := hT.norm_apply_sq_le u
  nlinarith [norm_nonneg (T u), norm_nonneg u]

lemma IsPosContraction.opNorm_le_one {T : H →L[ℂ] H} (hT : IsPosContraction T) :
    ‖T‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound T zero_le_one fun u => by simpa using hT.norm_apply_le u

/-- If `T` is a positive contraction and `Q` is an orthogonal projection (`IsStarProjection Q`),
then `(T Q)† (T Q) ≤ Q`. -/
lemma star_mul_proj_le {T Q : H →L[ℂ] H} (hT : IsPosContraction T) (hQ : IsStarProjection Q) :
    star (T * Q) * (T * Q) ≤ Q := by
  rw [ContinuousLinearMap.le_def]
  have hQ_adj : Q.adjoint = Q := hQ.isSelfAdjoint
  have hid : Q - star (T * Q) * (T * Q) = Q.adjoint ∘L (1 - T * T) ∘L Q := by
    rw [star_mul, hT.star_eq, hQ.isSelfAdjoint, hQ_adj]
    change Q - Q * T * (T * Q) = Q * (1 - T * T) * Q
    have hQ2 : Q * Q = Q := hQ.isIdempotentElem
    calc Q - Q * T * (T * Q)
        = Q * Q - Q * (T * T) * Q := by rw [hQ2]; noncomm_ring
      _ = Q * (1 - T * T) * Q := by noncomm_ring
  rw [hid]
  exact (ContinuousLinearMap.le_def.mp hT.mul_self_le_one).adjoint_conj Q

/-- Commutator identity `[T Q, Q T] = T Q T - Q T² Q` for a star projection `Q`. -/
lemma commutator_mul_proj {T Q : H →L[ℂ] H} (hQ : IsStarProjection Q) :
    (T * Q) * (Q * T) - (Q * T) * (T * Q) = T * Q * T - Q * (T * T) * Q := by
  have hQ2 : Q * Q = Q := hQ.isIdempotentElem
  calc (T * Q) * (Q * T) - (Q * T) * (T * Q)
      = T * (Q * Q) * T - Q * (T * T) * Q := by noncomm_ring
    _ = T * Q * T - Q * (T * T) * Q := by rw [hQ2]

/-- Key one-particle commutator bound: for a star projection `P`, `Q = 1 - P`, and positive
contraction `T`, `[T Q, Q T] = T Q T - Q T² Q ≤ 1`. -/
lemma commutator_mul_compl_le_one {P T : H →L[ℂ] H} (hP : IsStarProjection P)
    (hT : IsPosContraction T) :
    (T * (1 - P)) * ((1 - P) * T) - ((1 - P) * T) * (T * (1 - P)) ≤ 1 := by
  set Q : H →L[ℂ] H := 1 - P
  have hQ : IsStarProjection Q := hP.one_sub
  rw [ContinuousLinearMap.le_def]
  have hid : 1 - ((T * Q) * (Q * T) - (Q * T) * (T * Q)) =
      (1 - T * T) + T.adjoint ∘L P ∘L T + (T * Q).adjoint ∘L (T * Q) := by
    have hT_adj : T.adjoint = T := hT.adjoint_eq
    have hTQ_adj : (T * Q).adjoint = Q * T := by
      change star (T * Q) = Q * T
      rw [star_mul, hT.star_eq, hQ.isSelfAdjoint]
    rw [commutator_mul_proj hQ, hT_adj, hTQ_adj]
    change 1 - (T * Q * T - Q * (T * T) * Q) =
      (1 - T * T) + T * P * T + (Q * T) * (T * Q)
    have hPQ : Q = 1 - P := rfl
    nth_rw 1 [hPQ]
    noncomm_ring
  rw [hid]
  have h1 : (1 - T * T).IsPositive := ContinuousLinearMap.le_def.mp hT.mul_self_le_one
  have hPpos : P.IsPositive := ContinuousLinearMap.IsPositive.of_isStarProjection hP
  have h2 : (T.adjoint ∘L P ∘L T).IsPositive := hPpos.adjoint_conj T
  have h3 : ((T * Q).adjoint ∘L (T * Q)).IsPositive :=
    ContinuousLinearMap.isPositive_adjoint_comp_self (T * Q)
  exact (h1.add h2).add h3

/-! ### Rank-`j` orthogonal projections and finite-rank trace pairing -/

/-- The orthogonal projection `∑_{i=1}^j |e_i⟩⟨e_i|` onto the span of `e : Fin j → H`. -/
def rankProj {j : ℕ} (e : Fin j → H) : H →L[ℂ] H :=
  ∑ i : Fin j, InnerProductSpace.rankOne ℂ (e i) (e i)

omit [CompleteSpace H] in
lemma rankProj_apply {j : ℕ} (e : Fin j → H) (v : H) :
    rankProj e v = ∑ i : Fin j, ⟪e i, v⟫_ℂ • e i := by
  simp [rankProj]

omit [CompleteSpace H] in
lemma rankProj_apply_self {j : ℕ} {e : Fin j → H} (he : Orthonormal ℂ e) (i : Fin j) :
    rankProj e (e i) = e i := by
  rw [rankProj_apply]
  rw [Finset.sum_eq_single i]
  · simp [he.1 i]
  · intro k _ hki
    simp [he.2 hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma isSelfAdjoint_rankProj {j : ℕ} (e : Fin j → H) :
    IsSelfAdjoint (rankProj e) := by
  change star (rankProj e) = rankProj e
  unfold rankProj
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact InnerProductSpace.adjoint_rankOne (e i) (e i)

lemma isStarProjection_rankProj {j : ℕ} {e : Fin j → H} (he : Orthonormal ℂ e) :
    IsStarProjection (rankProj e) := by
  refine ⟨?_, isSelfAdjoint_rankProj e⟩
  change rankProj e * rankProj e = rankProj e
  ext v
  change rankProj e (rankProj e v) = rankProj e v
  nth_rw 2 [rankProj_apply]
  rw [map_sum]
  simp_rw [map_smul, rankProj_apply_self he]
  exact (rankProj_apply e v).symm

/-- Expansion of `P T` as a finite sum of rank-one operators `∑_i |e_i⟩⟨T e_i|` when `T` is
self-adjoint and `P = rankProj e`. -/
lemma rankProj_mul_of_isSelfAdjoint {j : ℕ} (e : Fin j → H) {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) :
    rankProj e * T = ∑ i : Fin j, InnerProductSpace.rankOne ℂ (e i) (T (e i)) := by
  unfold rankProj
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change InnerProductSpace.rankOne ℂ (e i) (e i) ∘L T =
    InnerProductSpace.rankOne ℂ (e i) (T (e i))
  rw [InnerProductSpace.rankOne_comp]
  have hT_adj : T.adjoint = T := hT
  rw [hT_adj]

/-- Basis-independent predicate that `P : H →L[ℂ] H` is an orthogonal projection of finite rank `j`. -/
def IsRankProj (j : ℕ) (P : H →L[ℂ] H) : Prop :=
  IsStarProjection P ∧ FiniteDimensional ℂ (LinearMap.range P.toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range P.toLinearMap) = j

/-- An orthonormal basis of `LinearMap.range (rankProj e).toLinearMap` induced by `e : Fin j → H`. -/
def rankProjRangeBasis {j : ℕ} {e : Fin j → H} (he : Orthonormal ℂ e) :
    OrthonormalBasis (Fin j) ℂ (LinearMap.range (rankProj e).toLinearMap) :=
  let eV : Fin j → LinearMap.range (rankProj e).toLinearMap :=
    fun i => ⟨e i, ⟨e i, rankProj_apply_self he i⟩⟩
  have heV : Orthonormal ℂ eV := by
    rw [orthonormal_iff_ite]
    intro i k
    change ⟪e i, e k⟫_ℂ = if i = k then 1 else 0
    exact orthonormal_iff_ite.mp he i k
  have hsp : (⊤ : Submodule ℂ (LinearMap.range (rankProj e).toLinearMap)) ≤
      Submodule.span ℂ (Set.range eV) := by
    rintro ⟨u, y, rfl⟩ _
    have hu : (rankProj e).toLinearMap y = rankProj e (rankProj e y) := by
      have hidem : rankProj e * rankProj e = rankProj e :=
        (isStarProjection_rankProj he).isIdempotentElem
      exact (ContinuousLinearMap.ext_iff.mp hidem y).symm
    have hsum : (⟨(rankProj e).toLinearMap y, ⟨y, rfl⟩⟩ :
        LinearMap.range (rankProj e).toLinearMap) =
        ∑ i : Fin j, ⟪e i, rankProj e y⟫_ℂ • eV i := by
      ext1
      change (rankProj e).toLinearMap y = (∑ i : Fin j, ⟪e i, rankProj e y⟫_ℂ • eV i).1
      rw [hu, rankProj_apply, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  OrthonormalBasis.mk heV hsp

@[simp]
lemma rankProjRangeBasis_coe {j : ℕ} {e : Fin j → H} (he : Orthonormal ℂ e) (i : Fin j) :
    ((rankProjRangeBasis he i : LinearMap.range (rankProj e).toLinearMap) : H) = e i := by
  simp [rankProjRangeBasis]

lemma isRankProj_rankProj {j : ℕ} {e : Fin j → H} (he : Orthonormal ℂ e) :
    IsRankProj j (rankProj e) := by
  let b := (rankProjRangeBasis he).toBasis
  have hfin : FiniteDimensional ℂ (LinearMap.range (rankProj e).toLinearMap) :=
    Module.Finite.of_basis b
  refine ⟨isStarProjection_rankProj he, hfin, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- A bounded operator `P` is a rank-`j` orthogonal projection if and only if it has the form
`∑_{i=1}^j |e_i⟩⟨e_i|` for an orthonormal family `e : Fin j → H`. -/
lemma isRankProj_iff_exists_orthonormal (j : ℕ) (P : H →L[ℂ] H) :
    IsRankProj j P ↔ ∃ e : Fin j → H, Orthonormal ℂ e ∧ P = rankProj e := by
  constructor
  · rintro ⟨hP, hfin, hdim⟩
    let b0 := @stdOrthonormalBasis ℂ _ (LinearMap.range P.toLinearMap) _ _ hfin
    let b : OrthonormalBasis (Fin j) ℂ (LinearMap.range P.toLinearMap) :=
      b0.reindex (Fintype.equivOfCardEq (by simp [hdim]))
    let e : Fin j → H := fun i => (b i : H)
    have he : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]
      intro i k
      change ⟪b i, b k⟫_ℂ = if i = k then 1 else 0
      exact orthonormal_iff_ite.mp b.orthonormal i k
    refine ⟨e, he, ?_⟩
    ext v
    have hv_mem : P v ∈ LinearMap.range P.toLinearMap := ⟨v, rfl⟩
    let pv : LinearMap.range P.toLinearMap := ⟨P v, hv_mem⟩
    have hrepr := b.sum_repr pv
    have hval : P v = ∑ i : Fin j, ⟪b i, pv⟫_ℂ • e i := by
      have h1 := congr_arg Subtype.val hrepr
      simpa [e, OrthonormalBasis.repr_apply_apply, AddSubmonoidClass.coe_finsetSum] using h1.symm
    rw [hval, rankProj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    change ⟪e i, P v⟫_ℂ = ⟪e i, v⟫_ℂ
    have hP_adj : P.adjoint = P := hP.isSelfAdjoint
    rw [← ContinuousLinearMap.adjoint_inner_left, hP_adj]
    rcases (b i).2 with ⟨w, hw⟩
    have hPei : P (e i) = e i := by
      change P (b i).1 = (b i).1
      rw [← hw]
      have hidem : P * P = P := hP.isIdempotentElem
      exact ContinuousLinearMap.ext_iff.mp hidem w
    rw [hPei]
  · rintro ⟨e, he, rfl⟩
    exact isRankProj_rankProj he

/-- Compression `u ↦ P (X u)` of `X : H →L[ℂ] H` to `LinearMap.range P.toLinearMap`. -/
def compressToRange (P X : H →L[ℂ] H) :
    LinearMap.range P.toLinearMap →ₗ[ℂ] LinearMap.range P.toLinearMap where
  toFun u := ⟨P (X u.1), ⟨X u.1, rfl⟩⟩
  map_add' u v := by ext; simp
  map_smul' c u := by ext; simp

/-- Basis-independent finite-rank trace `Tr(P X)` defined as the trace of the compression
of `X` to `range P`. Works on both finite- and infinite-dimensional Hilbert spaces `H`. -/
def projTrace (P X : H →L[ℂ] H) : ℂ :=
  LinearMap.trace ℂ (LinearMap.range P.toLinearMap) (compressToRange P X)

/-- Real part `Re Tr(P X)` of the finite-rank trace pairing. -/
def projTraceRe (P X : H →L[ℂ] H) : ℝ :=
  (projTrace P X).re

/-- In any orthonormal basis `e : Fin j → H` of `P`, `projTrace P X = ∑_i ⟪e_i, X e_i⟫`. -/
lemma projTrace_eq_sum_orthonormal {j : ℕ} {e : Fin j → H} (he : Orthonormal ℂ e)
    {P : H →L[ℂ] H} (hP : P = rankProj e) (X : H →L[ℂ] H) :
    projTrace P X = ∑ i : Fin j, ⟪e i, X (e i)⟫_ℂ := by
  subst hP
  let b := rankProjRangeBasis he
  unfold projTrace
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
  change ⟪(b i : H), rankProj e (X (b i : H))⟫_ℂ = ⟪e i, X (e i)⟫_ℂ
  rw [rankProjRangeBasis_coe he i]
  have hP_adj : (rankProj e).adjoint = rankProj e := isSelfAdjoint_rankProj e
  rw [← ContinuousLinearMap.adjoint_inner_left, hP_adj, rankProj_apply_self he i]

lemma projTraceRe_eq_sum_orthonormal {j : ℕ} {e : Fin j → H} (he : Orthonormal ℂ e)
    {P : H →L[ℂ] H} (hP : P = rankProj e) (X : H →L[ℂ] H) :
    projTraceRe P X = ∑ i : Fin j, RCLike.re ⟪e i, X (e i)⟫_ℂ := by
  unfold projTraceRe
  rw [projTrace_eq_sum_orthonormal he hP X, Complex.re_sum]
  rfl

/-- When `P` is a rank-`j` orthogonal projection and `X` is self-adjoint, `projTrace P X` is real. -/
lemma ofReal_projTraceRe_eq_projTrace {j : ℕ} {P X : H →L[ℂ] H} (hP : IsRankProj j P)
    (hX : IsSelfAdjoint X) :
    ((projTraceRe P X : ℝ) : ℂ) = projTrace P X := by
  rcases (isRankProj_iff_exists_orthonormal j P).mp hP with ⟨e, he, hPe⟩
  rw [projTraceRe_eq_sum_orthonormal he hPe X, projTrace_eq_sum_orthonormal he hPe X,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsym : ⟪X (e i), e i⟫_ℂ = ⟪e i, X (e i)⟫_ℂ := by
    have h' : X.adjoint = X := hX
    rw [← ContinuousLinearMap.adjoint_inner_left, h']
  have hconj : starRingEnd ℂ ⟪e i, X (e i)⟫_ℂ = ⟪e i, X (e i)⟫_ℂ := by
    rw [inner_conj_symm, hsym]
  exact Complex.conj_eq_iff_re.mp hconj

lemma projTraceRe_nonneg {j : ℕ} {P X : H →L[ℂ] H} (hP : IsRankProj j P) (hX : 0 ≤ X) :
    0 ≤ projTraceRe P X := by
  rcases (isRankProj_iff_exists_orthonormal j P).mp hP with ⟨e, he, hPe⟩
  rw [projTraceRe_eq_sum_orthonormal he hPe X]
  have hXpos : X.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hX
  exact Finset.sum_nonneg fun i _ => hXpos.re_inner_nonneg_right (e i)

lemma projTraceRe_le_rank {j : ℕ} {P X : H →L[ℂ] H} (hP : IsRankProj j P) (hX : X ≤ 1) :
    projTraceRe P X ≤ (j : ℝ) := by
  rcases (isRankProj_iff_exists_orthonormal j P).mp hP with ⟨e, he, hPe⟩
  rw [projTraceRe_eq_sum_orthonormal he hPe X]
  have h1X : (1 - X).IsPositive := ContinuousLinearMap.le_def.mp hX
  calc ∑ i : Fin j, RCLike.re ⟪e i, X (e i)⟫_ℂ
      ≤ ∑ _i : Fin j, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h0 := h1X.re_inner_nonneg_right (e i)
        rw [sub_apply, one_apply_eq_self, inner_sub_right,
          map_sub, inner_self_eq_norm_sq, he.1 i, one_pow] at h0
        linarith
    _ = (j : ℝ) := by simp

omit [CompleteSpace H] in
/-- On a finite-dimensional Hilbert space `H`, the trace of a rank-one operator `|u⟩⟨w|` is `⟪w, u⟫`. -/
lemma trace_rankOne [FiniteDimensional ℂ H] (u w : H) :
    LinearMap.trace ℂ H (InnerProductSpace.rankOne ℂ u w).toLinearMap = ⟪w, u⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  calc ∑ α, Matrix.diag
          (LinearMap.toMatrix b.toBasis b.toBasis (InnerProductSpace.rankOne ℂ u w).toLinearMap) α
      = ∑ α, ⟪b α, InnerProductSpace.rankOne ℂ u w (b α)⟫_ℂ := by
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.repr_apply_apply]
        rfl
    _ = ∑ α, ⟪w, (⟪b α, u⟫_ℂ • b α)⟫_ℂ := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right, mul_comm]
    _ = ⟪w, ∑ α, ⟪b α, u⟫_ℂ • b α⟫_ℂ := by rw [← inner_sum]
    _ = ⟪w, u⟫_ℂ := by
        have hrepr : ∑ α, ⟪b α, u⟫_ℂ • b α = u := by
          simpa [OrthonormalBasis.repr_apply_apply] using b.sum_repr u
        rw [hrepr]

/-- On a finite-dimensional Hilbert space `H`, `projTrace P X` coincides with Mathlib's
`LinearMap.trace ℂ H (P * X).toLinearMap`. -/
lemma projTrace_eq_linearMap_trace_mul [FiniteDimensional ℂ H] {j : ℕ} {P : H →L[ℂ] H}
    (hP : IsRankProj j P) (X : H →L[ℂ] H) :
    projTrace P X = LinearMap.trace ℂ H (P * X).toLinearMap := by
  rcases (isRankProj_iff_exists_orthonormal j P).mp hP with ⟨e, he, rfl⟩
  rw [projTrace_eq_sum_orthonormal he rfl X]
  have hPX : rankProj e * X = ∑ i : Fin j, InnerProductSpace.rankOne ℂ (e i) (X.adjoint (e i)) := by
    unfold rankProj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact InnerProductSpace.rankOne_comp (e i) (e i) X
  rw [hPX, ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_rankOne, ContinuousLinearMap.adjoint_inner_left]

/-- On a finite-dimensional Hilbert space `H`, `projTrace P X` also coincides with
`LinearMap.trace ℂ H (X * P).toLinearMap`. -/
lemma projTrace_eq_linearMap_trace_mul_right [FiniteDimensional ℂ H] {j : ℕ} {P : H →L[ℂ] H}
    (hP : IsRankProj j P) (X : H →L[ℂ] H) :
    projTrace P X = LinearMap.trace ℂ H (X * P).toLinearMap := by
  rw [projTrace_eq_linearMap_trace_mul hP X, ContinuousLinearMap.toLinearMap_mul,
    ContinuousLinearMap.toLinearMap_mul, LinearMap.trace_mul_comm]

end OneParticleOperators

end RoundDrop.Number
