-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.NumberOneParticle

/-!
# One-coordinate tensor operators, CAR representation, occupation, and second-moment bounds

This module develops:
1. `OneCoordTensor`: one-coordinate unital `⋆`-algebra homomorphisms `X ↦ X^{(r)}` on a
   `j`-particle Hilbert space `Ej`, commuting on distinct coordinates, together with the one-body
   sum `S(X) = ∑_{r=1}^j X^{(r)}`, its commutator `[S(X), S(Y)] = S([X, Y])`, and the tensor-space
   norm bounds on `A = S(T Q)` and `A† = S(Q T)`.
2. `PermTensor`: coordinate permutation unitaries on `Ej`, defining the antisymmetric subspace
   `antisymSubspace`, proving its invariance under `S(X)`, and equating single-coordinate marginals.
3. `CARRep` and `AntisymCARRep`: Hilbert-space CAR representation `{a(u), a†(v)} = ⟪u, v⟫ • 1`
   on `F` and isometric representation `S(|u⟩⟨v|) = a†(u) a(v)` on `j`-particle antisymmetric
   vectors.
4. `oneRDM`, `IsOneRDM`, and `nOut`: construction and uniqueness of the one-particle density
   matrix `Γ`, Pauli exclusion `0 ≤ Γ ≤ 1`, finite-dimensional trace `Tr Γ = j`, and the identity
   `n_out = j - Tr(Π Γ) = Re ⟪f, S(1 - Π) f⟫`.
5. Standalone second-moment bounds:
   `‖(S(P T) - Tr(P T)) f‖² ≤ j n` and
   `‖(S(T) - Tr(P T)) f‖ ≤ √(j n) + √(j (n + 1)) ≤ 2 √(j (n + 1))`.
-/

@[expose] public section

noncomputable section

namespace RoundDrop.Number

open scoped BigOperators InnerProductSpace ComplexOrder

section FiniteCauchy

/-- Cauchy--Schwarz inequality for the squared norm of a finite sum over `Fin j` in any normed
add-comm group: `‖∑_{i=1}^j v_i‖² ≤ j ∑_{i=1}^j ‖v_i‖²`. -/
lemma norm_sum_fin_sq_le {E : Type*} [SeminormedAddCommGroup E] {j : ℕ} (v : Fin j → E) :
    ‖∑ i : Fin j, v i‖ ^ 2 ≤ (j : ℝ) * ∑ i : Fin j, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i : Fin j, v i‖ ≤ ∑ i : Fin j, ‖v i‖ := norm_sum_le Finset.univ v
  have h2 : ‖∑ i : Fin j, v i‖ ^ 2 ≤ (∑ i : Fin j, ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs : (∑ i : Fin j, (1 : ℝ) * ‖v i‖) ^ 2 ≤
      (∑ _i : Fin j, (1 : ℝ) ^ 2) * ∑ i : Fin j, ‖v i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖v i‖)
  have hcs' : (∑ i : Fin j, ‖v i‖) ^ 2 ≤ (j : ℝ) * ∑ i : Fin j, ‖v i‖ ^ 2 := by
    simpa using hcs
  exact h2.trans hcs'

end FiniteCauchy

/-! ## One-coordinate operators on the full `j`-particle tensor space -/

/-- Structural assumption for one-particle operators acting on each of `j` coordinates of a
many-body Hilbert space `Ej`, commuting on distinct coordinates. All fields are purely equational. -/
structure OneCoordTensor (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (j : ℕ) (Ej : Type*) [NormedAddCommGroup Ej]
    [InnerProductSpace ℂ Ej] [CompleteSpace Ej] where
  /-- Action `X ↦ X^{(r)}` of a bounded one-particle operator on coordinate `r : Fin j`. -/
  coord : Fin j → ((H →L[ℂ] H) →⋆ₐ[ℂ] (Ej →L[ℂ] Ej))
  /-- Operators acting on distinct coordinates commute. -/
  coord_comm : ∀ {r s : Fin j}, r ≠ s → ∀ X Y : H →L[ℂ] H,
    coord r X * coord s Y = coord s Y * coord r X

section OneCoordCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {j : ℕ}
variable {Ej : Type*} [NormedAddCommGroup Ej] [InnerProductSpace ℂ Ej] [CompleteSpace Ej]

namespace OneCoordTensor

/-- The one-body operator `S(X) = ∑_{r=1}^j X^{(r)}` summing `X` over all `j` coordinates. -/
def oneBody (C : OneCoordTensor H j Ej) (X : H →L[ℂ] H) : Ej →L[ℂ] Ej :=
  ∑ r : Fin j, C.coord r X

@[simp]
lemma oneBody_zero (C : OneCoordTensor H j Ej) : C.oneBody 0 = 0 := by
  simp [oneBody]

lemma oneBody_add (C : OneCoordTensor H j Ej) (X Y : H →L[ℂ] H) :
    C.oneBody (X + Y) = C.oneBody X + C.oneBody Y := by
  simp [oneBody, map_add, Finset.sum_add_distrib]

lemma oneBody_sub (C : OneCoordTensor H j Ej) (X Y : H →L[ℂ] H) :
    C.oneBody (X - Y) = C.oneBody X - C.oneBody Y := by
  simp [oneBody, map_sub, Finset.sum_sub_distrib]

lemma oneBody_smul (C : OneCoordTensor H j Ej) (c : ℂ) (X : H →L[ℂ] H) :
    C.oneBody (c • X) = c • C.oneBody X := by
  simp [oneBody, map_smul, Finset.smul_sum]

lemma oneBody_finset_sum {ι : Type*} (C : OneCoordTensor H j Ej) (s : Finset ι)
    (X : ι → (H →L[ℂ] H)) :
    C.oneBody (∑ i ∈ s, X i) = ∑ i ∈ s, C.oneBody (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, C.oneBody_add, ih, Finset.sum_insert ha]

lemma oneBody_one (C : OneCoordTensor H j Ej) :
    C.oneBody 1 = (j : ℂ) • (1 : Ej →L[ℂ] Ej) := by
  ext v
  simp [oneBody, Nat.cast_smul_eq_nsmul]

lemma oneBody_star (C : OneCoordTensor H j Ej) (X : H →L[ℂ] H) :
    star (C.oneBody X) = C.oneBody (star X) := by
  unfold oneBody
  rw [star_sum]
  exact Finset.sum_congr rfl fun r _ => (map_star (C.coord r) X).symm

lemma oneBody_adjoint (C : OneCoordTensor H j Ej) (X : H →L[ℂ] H) :
    (C.oneBody X).adjoint = C.oneBody X.adjoint :=
  C.oneBody_star X

/-- Each coordinate homomorphism preserves the Loewner partial order. -/
lemma coord_mono (C : OneCoordTensor H j Ej) (r : Fin j) {X Y : H →L[ℂ] H} (h : X ≤ Y) :
    C.coord r X ≤ C.coord r Y :=
  starAlgHom_mono (C.coord r) h

/-- The one-body operator map `S` preserves the Loewner partial order. -/
lemma oneBody_mono (C : OneCoordTensor H j Ej) {X Y : H →L[ℂ] H} (h : X ≤ Y) :
    C.oneBody X ≤ C.oneBody Y := by
  unfold oneBody
  exact Finset.sum_le_sum fun r _ => C.coord_mono r h

lemma oneBody_nonneg (C : OneCoordTensor H j Ej) {X : H →L[ℂ] H} (h : 0 ≤ X) :
    0 ≤ C.oneBody X := by
  simpa using C.oneBody_mono h

lemma re_inner_oneBody_le (C : OneCoordTensor H j Ej) {X Y : H →L[ℂ] H} (h : X ≤ Y) (f : Ej) :
    RCLike.re ⟪f, C.oneBody X f⟫_ℂ ≤ RCLike.re ⟪f, C.oneBody Y f⟫_ℂ := by
  have hpos : (C.oneBody Y - C.oneBody X).IsPositive :=
    ContinuousLinearMap.le_def.mp (C.oneBody_mono h)
  have h0 := hpos.re_inner_nonneg_right f
  rw [sub_apply, inner_sub_right, map_sub] at h0
  linarith

lemma re_inner_oneBody_nonneg (C : OneCoordTensor H j Ej) {X : H →L[ℂ] H} (h : 0 ≤ X) (f : Ej) :
    0 ≤ RCLike.re ⟪f, C.oneBody X f⟫_ℂ := by
  simpa using C.re_inner_oneBody_le h f

/-- Lie homomorphism identity `[S(X), S(Y)] = S([X, Y])` on the full `j`-particle tensor space. -/
lemma oneBody_commutator (C : OneCoordTensor H j Ej) (X Y : H →L[ℂ] H) :
    C.oneBody X * C.oneBody Y - C.oneBody Y * C.oneBody X =
      C.oneBody (X * Y - Y * X) := by
  unfold oneBody
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  calc ∑ r : Fin j, ((∑ s : Fin j, C.coord r X * C.coord s Y) -
          ∑ s : Fin j, C.coord r Y * C.coord s X)
      = ∑ r : Fin j, ((∑ s : Fin j, C.coord r X * C.coord s Y) -
          ∑ s : Fin j, C.coord s Y * C.coord r X) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_comm
    _ = ∑ r : Fin j, ∑ s : Fin j,
          (C.coord r X * C.coord s Y - C.coord s Y * C.coord r X) := by
        refine Finset.sum_congr rfl fun r _ => (Finset.sum_sub_distrib _ _).symm
    _ = ∑ r : Fin j, C.coord r (X * Y - Y * X) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [map_sub, map_mul, map_mul]
        · intro s _ hsr
          rw [C.coord_comm hsr.symm X Y, sub_self]
        · intro hr
          exact absurd (Finset.mem_univ r) hr

/-- **Step A** on the full tensor space: for `A = S(T Q)` with positive contraction `T` and
orthogonal projection `Q`, Cauchy--Schwarz over the `j` coordinates gives
`‖S(T Q) f‖² ≤ j Re ⟪f, S(Q) f⟫`. -/
lemma norm_sq_oneBody_mul_proj_le (C : OneCoordTensor H j Ej) {T Q : H →L[ℂ] H}
    (hT : IsPosContraction T) (hQ : IsStarProjection Q) (f : Ej) :
    ‖C.oneBody (T * Q) f‖ ^ 2 ≤ (j : ℝ) * RCLike.re ⟪f, C.oneBody Q f⟫_ℂ := by
  have hsum : C.oneBody (T * Q) f = ∑ r : Fin j, C.coord r (T * Q) f := by
    simp [oneBody]
  rw [hsum]
  refine (norm_sum_fin_sq_le _).trans ?_
  have hcoord : ∀ r : Fin j, ‖C.coord r (T * Q) f‖ ^ 2 ≤ RCLike.re ⟪f, C.coord r Q f⟫_ℂ := by
    intro r
    have hnorm : ‖C.coord r (T * Q) f‖ ^ 2 =
        RCLike.re ⟪f, C.coord r (star (T * Q) * (T * Q)) f⟫_ℂ := by
      have hmul : C.coord r (star (T * Q) * (T * Q)) =
          (C.coord r (T * Q)).adjoint * C.coord r (T * Q) := by
        rw [map_mul, map_star]
        rfl
      rw [hmul]
      change ‖C.coord r (T * Q) f‖ ^ 2 =
        RCLike.re ⟪f, (C.coord r (T * Q)).adjoint (C.coord r (T * Q) f)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
    rw [hnorm]
    have hle : C.coord r (star (T * Q) * (T * Q)) ≤ C.coord r Q :=
      C.coord_mono r (star_mul_proj_le hT hQ)
    have hpos : (C.coord r Q - C.coord r (star (T * Q) * (T * Q))).IsPositive :=
      ContinuousLinearMap.le_def.mp hle
    have h0 := hpos.re_inner_nonneg_right f
    rw [sub_apply, inner_sub_right, map_sub] at h0
    linarith
  have hsum_Q : ∑ r : Fin j, RCLike.re ⟪f, C.coord r Q f⟫_ℂ = RCLike.re ⟪f, C.oneBody Q f⟫_ℂ := by
    have ha : C.oneBody Q f = ∑ r : Fin j, C.coord r Q f := by simp [oneBody]
    rw [ha, inner_sum, map_sum]
  calc (j : ℝ) * ∑ r : Fin j, ‖C.coord r (T * Q) f‖ ^ 2
      ≤ (j : ℝ) * ∑ r : Fin j, RCLike.re ⟪f, C.coord r Q f⟫_ℂ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hcoord r) (Nat.cast_nonneg j)
    _ = (j : ℝ) * RCLike.re ⟪f, C.oneBody Q f⟫_ℂ := by rw [hsum_Q]

/-- **Step C** on the full tensor space: for `A = S(T Q)` and `A† = S(Q T)` with `Q = 1 - P`,
`[A, A†] = S(T Q T - Q T² Q) ≤ j • 1`, hence `‖S(Q T) f‖² ≤ j (Re ⟪f, S(Q) f⟫ + ‖f‖²)`. -/
lemma norm_sq_oneBody_compl_mul_le (C : OneCoordTensor H j Ej) {P T : H →L[ℂ] H}
    (hP : IsStarProjection P) (hT : IsPosContraction T) (f : Ej) :
    ‖C.oneBody ((1 - P) * T) f‖ ^ 2 ≤
      (j : ℝ) * (RCLike.re ⟪f, C.oneBody (1 - P) f⟫_ℂ + ‖f‖ ^ 2) := by
  let Q : H →L[ℂ] H := 1 - P
  have hQ : IsStarProjection Q := hP.one_sub
  let A : Ej →L[ℂ] Ej := C.oneBody (T * Q)
  have hA_star : star A = C.oneBody (Q * T) := by
    rw [C.oneBody_star, star_mul, hT.star_eq, hQ.isSelfAdjoint]
  have hdiff : ‖(star A) f‖ ^ 2 - ‖A f‖ ^ 2 = RCLike.re ⟪f, (A * star A - star A * A) f⟫_ℂ := by
    have h1 : ‖(star A) f‖ ^ 2 = RCLike.re ⟪f, (A * star A) f⟫_ℂ := by
      have hinner : ⟪f, (A * star A) f⟫_ℂ = ⟪(star A) f, (star A) f⟫_ℂ := by
        change ⟪f, A ((star A) f)⟫_ℂ = _
        have hadj : (star A).adjoint = A := star_star A
        nth_rw 1 [← hadj]
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [hinner, inner_self_eq_norm_sq]
    have h2 : ‖A f‖ ^ 2 = RCLike.re ⟪f, (star A * A) f⟫_ℂ := by
      have hinner : ⟪f, (star A * A) f⟫_ℂ = ⟪A f, A f⟫_ℂ := by
        change ⟪f, A.adjoint (A f)⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_right]
      rw [hinner, inner_self_eq_norm_sq]
    rw [h1, h2, sub_apply, inner_sub_right, map_sub]
  have hcomm : A * star A - star A * A = C.oneBody ((T * Q) * (Q * T) - (Q * T) * (T * Q)) := by
    rw [hA_star]
    exact C.oneBody_commutator (T * Q) (Q * T)
  have hcomm_le : RCLike.re ⟪f, (A * star A - star A * A) f⟫_ℂ ≤ (j : ℝ) * ‖f‖ ^ 2 := by
    rw [hcomm]
    have hle1 : RCLike.re ⟪f, C.oneBody ((T * Q) * (Q * T) - (Q * T) * (T * Q)) f⟫_ℂ ≤
        RCLike.re ⟪f, C.oneBody 1 f⟫_ℂ :=
      C.re_inner_oneBody_le (commutator_mul_compl_le_one hP hT) f
    have hone : RCLike.re ⟪f, C.oneBody 1 f⟫_ℂ = (j : ℝ) * ‖f‖ ^ 2 := by
      rw [C.oneBody_one, smul_apply, one_apply_eq_self, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      simp [sq]
    exact hle1.trans_eq hone
  have hAf : ‖A f‖ ^ 2 ≤ (j : ℝ) * RCLike.re ⟪f, C.oneBody Q f⟫_ℂ :=
    C.norm_sq_oneBody_mul_proj_le hT hQ f
  rw [← hA_star]
  change ‖(star A) f‖ ^ 2 ≤ (j : ℝ) * (RCLike.re ⟪f, C.oneBody Q f⟫_ℂ + ‖f‖ ^ 2)
  linarith

end OneCoordTensor

end OneCoordCalculus

/-! ## Permutation action and antisymmetric vectors on the tensor space -/

/-- Coordinate permutation symmetry on `Ej` intertwining the coordinate actions `coord r`. -/
structure PermTensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {j : ℕ} {Ej : Type*} [NormedAddCommGroup Ej]
    [InnerProductSpace ℂ Ej] [CompleteSpace Ej] (C : OneCoordTensor H j Ej) where
  /-- Unitary action of `Equiv.Perm (Fin j)` permuting the `j` particle coordinates. -/
  perm : Equiv.Perm (Fin j) → (Ej ≃ₗᵢ[ℂ] Ej)
  /-- Equivariance of one-coordinate operators under permutations. -/
  perm_coord : ∀ (σ : Equiv.Perm (Fin j)) (r : Fin j) (X : H →L[ℂ] H) (g : Ej),
    perm σ (C.coord r X g) = C.coord (σ r) X (perm σ g)

section PermCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {j : ℕ}
variable {Ej : Type*} [NormedAddCommGroup Ej] [InnerProductSpace ℂ Ej] [CompleteSpace Ej]
variable {C : OneCoordTensor H j Ej}

namespace PermTensor

/-- The `j`-particle antisymmetric subspace `{g : Ej | ∀ σ, perm σ g = sign(σ) • g}`. -/
def antisymSubspace (P : PermTensor C) : Submodule ℂ Ej where
  carrier := {g : Ej | ∀ σ : Equiv.Perm (Fin j), P.perm σ g = (Equiv.Perm.sign σ : ℤ) • g}
  zero_mem' σ := by simp
  add_mem' {g₁ g₂} hg₁ hg₂ σ := by
    rw [map_add, hg₁ σ, hg₂ σ, smul_add]
  smul_mem' c {g} hg σ := by
    rw [map_smul, hg σ, smul_comm]

lemma mem_antisymSubspace_iff (P : PermTensor C) (g : Ej) :
    g ∈ P.antisymSubspace ↔
      ∀ σ : Equiv.Perm (Fin j), P.perm σ g = (Equiv.Perm.sign σ : ℤ) • g := Iff.rfl

/-- Every symmetric one-body sum `S(X)` commutes with every coordinate permutation `perm σ`. -/
lemma perm_oneBody (P : PermTensor C) (σ : Equiv.Perm (Fin j)) (X : H →L[ℂ] H) (g : Ej) :
    P.perm σ (C.oneBody X g) = C.oneBody X (P.perm σ g) := by
  have ha : ∀ h : Ej, C.oneBody X h = ∑ r : Fin j, C.coord r X h := fun h => by
    simp [OneCoordTensor.oneBody]
  rw [ha, ha, map_sum]
  simp only [P.perm_coord]
  exact Equiv.sum_comp σ (fun r => C.coord r X (P.perm σ g))

/-- The antisymmetric subspace is invariant under every one-body operator `S(X)`. -/
lemma oneBody_mem_antisymSubspace (P : PermTensor C) (X : H →L[ℂ] H) {g : Ej}
    (hg : g ∈ P.antisymSubspace) :
    C.oneBody X g ∈ P.antisymSubspace := by
  intro σ
  rw [P.perm_oneBody σ X g, hg σ, map_zsmul]

/-- On an antisymmetric vector, all `j` coordinates have identical one-particle expectation values. -/
lemma inner_coord_eq_of_mem (P : PermTensor C) {g : Ej} (hg : g ∈ P.antisymSubspace)
    (r s : Fin j) (X : H →L[ℂ] H) :
    ⟪g, C.coord r X g⟫_ℂ = ⟪g, C.coord s X g⟫_ℂ := by
  let σ : Equiv.Perm (Fin j) := Equiv.swap r s
  have h1 : ⟪g, C.coord r X g⟫_ℂ = ⟪P.perm σ g, P.perm σ (C.coord r X g)⟫_ℂ :=
    ((P.perm σ).inner_map_map g (C.coord r X g)).symm
  rw [h1, P.perm_coord σ r X g, Equiv.swap_apply_left r s, hg σ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- On an antisymmetric vector, `⟪g, S(X) g⟫ = j ⟪g, X^{(r)} g⟫` for every coordinate `r`. -/
lemma inner_oneBody_eq_mul_coord (P : PermTensor C) {g : Ej} (hg : g ∈ P.antisymSubspace)
    (r : Fin j) (X : H →L[ℂ] H) :
    ⟪g, C.oneBody X g⟫_ℂ = (j : ℂ) * ⟪g, C.coord r X g⟫_ℂ := by
  have ha : C.oneBody X g = ∑ s : Fin j, C.coord s X g := by simp [OneCoordTensor.oneBody]
  rw [ha, inner_sum]
  calc ∑ s : Fin j, ⟪g, C.coord s X g⟫_ℂ
      = ∑ _s : Fin j, ⟪g, C.coord r X g⟫_ℂ :=
        Finset.sum_congr rfl fun s _ => P.inner_coord_eq_of_mem hg s r X
    _ = (j : ℂ) * ⟪g, C.coord r X g⟫_ℂ := by simp

end PermTensor

end PermCalculus

/-! ## Hilbert-space CAR representation and antisymmetric `j`-particle bridge -/

/-- A Hilbert-space representation of the Canonical Anticommutation Relations (CAR) over the
one-particle space `H` on a Hilbert space `F`. Only linearity of creation and the fundamental
anticommutator `{a(u), a†(v)} = ⟪u, v⟫ • 1` (with `a(u) = (a†(u))†`) are assumed; boundedness of
`a†(u)` and `a(u)` in `u` is derived. -/
structure CARRep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] where
  /-- Creation operator `a†(u)`, complex-linear in `u : H`. -/
  create : H →ₗ[ℂ] (F →L[ℂ] F)
  /-- Canonical anticommutation relation `{a(u), a†(v)} = ⟪u, v⟫ • 1` where `a(u) = star (create u)`. -/
  anticomm_star_create : ∀ u v : H,
    star (create u) * create v + create v * star (create u) = ⟪u, v⟫_ℂ • (1 : F →L[ℂ] F)

section CARCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

namespace CARRep

/-- Annihilation operator `a(u) = (a†(u))†`, conjugate-linear in `u : H`. -/
def annihilate (R : CARRep H F) (u : H) : F →L[ℂ] F :=
  star (R.create u)

lemma star_create (R : CARRep H F) (u : H) : star (R.create u) = R.annihilate u := rfl

lemma adjoint_create (R : CARRep H F) (u : H) : (R.create u).adjoint = R.annihilate u := rfl

@[simp]
lemma star_annihilate (R : CARRep H F) (u : H) : star (R.annihilate u) = R.create u :=
  star_star (R.create u)

@[simp]
lemma adjoint_annihilate (R : CARRep H F) (u : H) : (R.annihilate u).adjoint = R.create u :=
  star_star (R.create u)

@[simp]
lemma annihilate_zero (R : CARRep H F) : R.annihilate 0 = 0 := by
  unfold annihilate
  rw [map_zero, star_zero]

lemma annihilate_add (R : CARRep H F) (u v : H) :
    R.annihilate (u + v) = R.annihilate u + R.annihilate v := by
  unfold annihilate
  rw [map_add, star_add]

lemma annihilate_smul (R : CARRep H F) (c : ℂ) (u : H) :
    R.annihilate (c • u) = starRingEnd ℂ c • R.annihilate u := by
  unfold annihilate
  rw [map_smul, star_smul]
  rfl

/-- `{a(u), a†(v)} = ⟪u, v⟫ • 1`. -/
lemma anticomm (R : CARRep H F) (u v : H) :
    R.annihilate u * R.create v + R.create v * R.annihilate u = ⟪u, v⟫_ℂ • (1 : F →L[ℂ] F) :=
  R.anticomm_star_create u v

/-- Fundamental fermionic norm identity derived from CAR:
`‖a†(u) ψ‖² + ‖a(u) ψ‖² = ‖u‖² ‖ψ‖²`. -/
lemma norm_create_sq_add_norm_annihilate_sq (R : CARRep H F) (u : H) (ψ : F) :
    ‖R.create u ψ‖ ^ 2 + ‖R.annihilate u ψ‖ ^ 2 = ‖u‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have hcar := ContinuousLinearMap.ext_iff.mp (R.anticomm u u) ψ
  have hinner := congr_arg (fun w => RCLike.re ⟪ψ, w⟫_ℂ) hcar
  have h1 : ⟪ψ, (R.annihilate u * R.create u) ψ⟫_ℂ = ⟪R.create u ψ, R.create u ψ⟫_ℂ := by
    change ⟪ψ, (R.create u).adjoint (R.create u ψ)⟫_ℂ = ⟪R.create u ψ, R.create u ψ⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
  have h2 : ⟪ψ, (R.create u * R.annihilate u) ψ⟫_ℂ = ⟪R.annihilate u ψ, R.annihilate u ψ⟫_ℂ := by
    change ⟪ψ, R.create u (R.annihilate u ψ)⟫_ℂ =
      ⟪R.annihilate u ψ, R.annihilate u ψ⟫_ℂ
    rw [← R.adjoint_annihilate, ContinuousLinearMap.adjoint_inner_right]
  rw [add_apply, inner_add_right, map_add, h1, h2,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq, smul_apply,
    one_apply_eq_self, inner_smul_right] at hinner
  have hrhs : RCLike.re (⟪u, u⟫_ℂ * ⟪ψ, ψ⟫_ℂ) = ‖u‖ ^ 2 * ‖ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp [sq]
  exact hinner.trans hrhs

lemma norm_create_sq_le (R : CARRep H F) (u : H) (ψ : F) :
    ‖R.create u ψ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖ψ‖ ^ 2 := by
  linarith [R.norm_create_sq_add_norm_annihilate_sq u ψ, sq_nonneg ‖R.annihilate u ψ‖]

lemma norm_annihilate_sq_le (R : CARRep H F) (u : H) (ψ : F) :
    ‖R.annihilate u ψ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖ψ‖ ^ 2 := by
  linarith [R.norm_create_sq_add_norm_annihilate_sq u ψ, sq_nonneg ‖R.create u ψ‖]

lemma norm_create_apply_le (R : CARRep H F) (u : H) (ψ : F) :
    ‖R.create u ψ‖ ≤ ‖u‖ * ‖ψ‖ := by
  have h := R.norm_create_sq_le u ψ
  rw [← mul_pow] at h
  nlinarith [norm_nonneg (R.create u ψ), mul_nonneg (norm_nonneg u) (norm_nonneg ψ)]

lemma norm_annihilate_apply_le (R : CARRep H F) (u : H) (ψ : F) :
    ‖R.annihilate u ψ‖ ≤ ‖u‖ * ‖ψ‖ := by
  have h := R.norm_annihilate_sq_le u ψ
  rw [← mul_pow] at h
  nlinarith [norm_nonneg (R.annihilate u ψ), mul_nonneg (norm_nonneg u) (norm_nonneg ψ)]

/-! ### Construction of the one-particle density matrix (1-RDM) via Riesz representation -/

/-- Auxiliary complex-linear functional `u ↦ ⟪a(u) ψ, a(v) ψ⟫` used to construct `oneRDM`. -/
def rdmFunctionalLinear (R : CARRep H F) (ψ : F) (v : H) : H →ₗ[ℂ] ℂ where
  toFun u := ⟪R.annihilate u ψ, R.annihilate v ψ⟫_ℂ
  map_add' u₁ u₂ := by rw [R.annihilate_add, add_apply, inner_add_left]
  map_smul' c u := by
    rw [R.annihilate_smul, smul_apply, inner_smul_left,
      RingHomCompTriple.comp_apply, RingHom.id_apply, smul_eq_mul]

/-- Bounded linear functional `u ↦ ⟪a(u) ψ, a(v) ψ⟫` in `StrongDual ℂ H`. -/
def rdmFunctional (R : CARRep H F) (ψ : F) (v : H) : StrongDual ℂ H :=
  (rdmFunctionalLinear R ψ v).mkContinuous (‖ψ‖ * ‖R.annihilate v ψ‖) fun u => by
    calc ‖rdmFunctionalLinear R ψ v u‖
        = ‖⟪R.annihilate u ψ, R.annihilate v ψ⟫_ℂ‖ := rfl
      _ ≤ ‖R.annihilate u ψ‖ * ‖R.annihilate v ψ‖ := norm_inner_le_norm _ _
      _ ≤ (‖u‖ * ‖ψ‖) * ‖R.annihilate v ψ‖ :=
          mul_le_mul_of_nonneg_right (R.norm_annihilate_apply_le u ψ) (norm_nonneg _)
      _ = (‖ψ‖ * ‖R.annihilate v ψ‖) * ‖u‖ := by ring

/-- Underlying linear operator of the one-particle density matrix via Fréchet--Riesz duality. -/
def oneRDMLinear (R : CARRep H F) (ψ : F) : H →ₗ[ℂ] H where
  toFun v := (InnerProductSpace.toDual ℂ H).symm (rdmFunctional R ψ v)
  map_add' v₁ v₂ := by
    have h : rdmFunctional R ψ (v₁ + v₂) = rdmFunctional R ψ v₁ + rdmFunctional R ψ v₂ := by
      ext u
      change ⟪R.annihilate u ψ, R.annihilate (v₁ + v₂) ψ⟫_ℂ =
        ⟪R.annihilate u ψ, R.annihilate v₁ ψ⟫_ℂ + ⟪R.annihilate u ψ, R.annihilate v₂ ψ⟫_ℂ
      rw [R.annihilate_add, add_apply, inner_add_right]
    rw [h, map_add]
  map_smul' c v := by
    have h : rdmFunctional R ψ (c • v) = starRingEnd ℂ c • rdmFunctional R ψ v := by
      ext u
      change ⟪R.annihilate u ψ, R.annihilate (c • v) ψ⟫_ℂ =
        starRingEnd ℂ c * ⟪R.annihilate u ψ, R.annihilate v ψ⟫_ℂ
      rw [R.annihilate_smul, smul_apply, inner_smul_right]
    rw [h, LinearIsometryEquiv.map_smulₛₗ, RingHom.id_apply]
    have hcc : starRingEnd ℂ (starRingEnd ℂ c) = c := star_star c
    rw [hcc]

/-- The one-particle density matrix `Γ : H →L[ℂ] H` of any state `ψ : F` in a CAR representation,
characterized by `⟪u, Γ v⟫ = ⟪ψ, a†(v) a(u) ψ⟫ = ⟪a(v) ψ, a(u) ψ⟫`. -/
def oneRDM (R : CARRep H F) (ψ : F) : H →L[ℂ] H :=
  (oneRDMLinear R ψ).mkContinuous (‖ψ‖ ^ 2) fun v => by
    change ‖(InnerProductSpace.toDual ℂ H).symm (rdmFunctional R ψ v)‖ ≤ ‖ψ‖ ^ 2 * ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    refine (LinearMap.mkContinuous_norm_le _
      (mul_nonneg (norm_nonneg ψ) (norm_nonneg _)) _).trans ?_
    calc ‖ψ‖ * ‖R.annihilate v ψ‖
        ≤ ‖ψ‖ * (‖v‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (R.norm_annihilate_apply_le v ψ) (norm_nonneg ψ)
      _ = ‖ψ‖ ^ 2 * ‖v‖ := by ring

/-- Fundamental matrix-element identity of `oneRDM`: `⟪u, Γ v⟫ = ⟪a(v) ψ, a(u) ψ⟫`. -/
lemma inner_oneRDM (R : CARRep H F) (ψ : F) (u v : H) :
    ⟪u, R.oneRDM ψ v⟫_ℂ = ⟪R.annihilate v ψ, R.annihilate u ψ⟫_ℂ := by
  have h : ⟪R.oneRDM ψ v, u⟫_ℂ = ⟪R.annihilate u ψ, R.annihilate v ψ⟫_ℂ := by
    simp [oneRDM, oneRDMLinear, rdmFunctional, rdmFunctionalLinear]
  rw [← inner_conj_symm, h, inner_conj_symm]

lemma inner_oneRDM_eq_create_annihilate (R : CARRep H F) (ψ : F) (u v : H) :
    ⟪u, R.oneRDM ψ v⟫_ℂ = ⟪ψ, R.create v (R.annihilate u ψ)⟫_ℂ := by
  rw [R.inner_oneRDM ψ u v]
  change ⟪(R.create v).adjoint ψ, R.annihilate u ψ⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- `oneRDM` is always positive (`0 ≤ Γ`). -/
lemma oneRDM_nonneg (R : CARRep H F) (ψ : F) : 0 ≤ R.oneRDM ψ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro u
  have h : ⟪R.oneRDM ψ u, u⟫_ℂ = ((‖R.annihilate u ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, R.inner_oneRDM ψ u u, inner_conj_symm, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hre : RCLike.re ⟪R.oneRDM ψ u, u⟫_ℂ = ‖R.annihilate u ψ‖ ^ 2 := by
    rw [h]
    simp [sq]
  exact ⟨by rw [hre, h], by rw [hre]; exact sq_nonneg _⟩

/-- Pauli exclusion bound for `oneRDM`: when `‖ψ‖ = 1`, `Γ ≤ 1`. -/
lemma oneRDM_le_one (R : CARRep H F) {ψ : F} (hψ : ‖ψ‖ = 1) : R.oneRDM ψ ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  intro u
  have h : ⟪(1 - R.oneRDM ψ) u, u⟫_ℂ = ((‖u‖ ^ 2 - ‖R.annihilate u ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left,
      inner_self_eq_norm_sq_to_K, ← inner_conj_symm, R.inner_oneRDM ψ u u, inner_conj_symm,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hre : RCLike.re ⟪(1 - R.oneRDM ψ) u, u⟫_ℂ = ‖u‖ ^ 2 - ‖R.annihilate u ψ‖ ^ 2 := by
    rw [h]
    simp [sq]
  refine ⟨by rw [hre, h], ?_⟩
  rw [hre]
  have hle := R.norm_annihilate_sq_le u ψ
  rw [hψ, one_pow, mul_one] at hle
  linarith

end CARRep

end CARCalculus

/-! ## Representation of one-body operators restricted to `j`-particle antisymmetric vectors -/

/-- Structural bridge connecting the `j`-coordinate tensor calculus `C : OneCoordTensor H j Ej`
and a Hilbert-space CAR representation `R : CARRep H F` on an `S`-invariant `j`-particle
antisymmetric sector `sector : Submodule ℂ Ej`: restricted to `sector`, rank-one one-body
operators `S(|u⟩⟨v|)` are represented by `a†(u) a(v)`. All fields are equational. -/
structure AntisymCARRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {j : ℕ} {Ej : Type*} [NormedAddCommGroup Ej]
    [InnerProductSpace ℂ Ej] [CompleteSpace Ej] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (C : OneCoordTensor H j Ej)
    (R : CARRep H F) where
  /-- The `j`-particle antisymmetric subspace of `Ej`. -/
  sector : Submodule ℂ Ej
  /-- Invariance of `sector` under one-body operators `S(X)`. -/
  oneBody_mem : ∀ (X : H →L[ℂ] H) {g : Ej}, g ∈ sector → C.oneBody X g ∈ sector
  /-- Isometric embedding of the `j`-particle antisymmetric sector into the CAR space `F`. -/
  embed : sector →ₗᵢ[ℂ] F
  /-- Second-quantized representation of rank-one one-body operators on `sector`:
  `S(|u⟩⟨v|) g ↦ a†(u) a(v) (embed g)`. -/
  embed_oneBody_rankOne : ∀ (u v : H) (g : sector),
    embed ⟨C.oneBody (InnerProductSpace.rankOne ℂ u v) g.1, oneBody_mem _ g.2⟩ =
      R.create u (R.annihilate v (embed g))

section AntisymSecondMoment

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {j : ℕ}
variable {Ej : Type*} [NormedAddCommGroup Ej] [InnerProductSpace ℂ Ej] [CompleteSpace Ej]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Build an `AntisymCARRep` directly from coordinate permutations `P : PermTensor C`, where
invariance of `P.antisymSubspace` under `S(X)` is proved automatically. -/
def PermTensor.toAntisymCARRep {C : OneCoordTensor H j Ej} (P : PermTensor C)
    (R : CARRep H F) (embed : P.antisymSubspace →ₗᵢ[ℂ] F)
    (h_rankOne : ∀ (u v : H) (g : P.antisymSubspace),
      embed ⟨C.oneBody (InnerProductSpace.rankOne ℂ u v) g.1,
        P.oneBody_mem_antisymSubspace _ g.2⟩ =
        R.create u (R.annihilate v (embed g))) :
    AntisymCARRep C R where
  sector := P.antisymSubspace
  oneBody_mem := P.oneBody_mem_antisymSubspace
  embed := embed
  embed_oneBody_rankOne := h_rankOne

/-- Build an `AntisymCARRep` when `Ej = F` and `sector : Submodule ℂ F` lives directly inside `F`. -/
def AntisymCARRep.ofSubmodule {C : OneCoordTensor H j F} {R : CARRep H F}
    (sector : Submodule ℂ F)
    (oneBody_mem : ∀ (X : H →L[ℂ] H) {g : F}, g ∈ sector → C.oneBody X g ∈ sector)
    (h_rankOne : ∀ (u v : H) {g : F}, g ∈ sector →
      C.oneBody (InnerProductSpace.rankOne ℂ u v) g = R.create u (R.annihilate v g)) :
    AntisymCARRep C R where
  sector := sector
  oneBody_mem := oneBody_mem
  embed := sector.subtypeₗᵢ
  embed_oneBody_rankOne u v g := h_rankOne u v g.2

/-- Defining relation for `Γ : H →L[ℂ] H` to be the one-particle density matrix of `f : Ej`:
`⟪u, Γ v⟫ = ⟪f, S(|v⟩⟨u|) f⟫` for all `u, v : H`. -/
def IsOneRDM (C : OneCoordTensor H j Ej) (f : Ej) (Γ : H →L[ℂ] H) : Prop :=
  ∀ u v : H, ⟪u, Γ v⟫_ℂ = ⟪f, C.oneBody (InnerProductSpace.rankOne ℂ v u) f⟫_ℂ

/-- The number of particles outside the rank-`j` projection `P`: `n_out = j - Re Tr(P Γ)`. -/
def nOut (j : ℕ) (P Γ : H →L[ℂ] H) : ℝ :=
  (j : ℝ) - projTraceRe P Γ

namespace AntisymCARRep

variable {C : OneCoordTensor H j Ej} {R : CARRep H F}

/-- The canonical one-particle density matrix of an antisymmetric `j`-particle vector `f ∈ sector`. -/
def oneRDM (A : AntisymCARRep C R) (f : Ej) (hf : f ∈ A.sector) : H →L[ℂ] H :=
  R.oneRDM (A.embed ⟨f, hf⟩)

/-- `A.oneRDM f hf` satisfies the defining 1-RDM identity `IsOneRDM C f (A.oneRDM f hf)`. -/
lemma isOneRDM_oneRDM (A : AntisymCARRep C R) {f : Ej} (hf : f ∈ A.sector) :
    IsOneRDM C f (A.oneRDM f hf) := by
  intro u v
  unfold oneRDM
  rw [R.inner_oneRDM_eq_create_annihilate, ← A.embed_oneBody_rankOne v u ⟨f, hf⟩,
    LinearIsometry.inner_map_map]
  rfl

/-- Uniqueness of the one-particle density matrix: any `Γ` satisfying `IsOneRDM C f Γ` equals
`A.oneRDM f hf`. -/
lemma eq_oneRDM_of_isOneRDM (A : AntisymCARRep C R) {f : Ej} (hf : f ∈ A.sector)
    {Γ : H →L[ℂ] H} (hΓ : IsOneRDM C f Γ) :
    Γ = A.oneRDM f hf := by
  ext v
  refine ext_inner_left ℂ fun u => ?_
  rw [hΓ u v, A.isOneRDM_oneRDM hf u v]

/-- For an antisymmetric `j`-particle vector `f` on a finite-dimensional one-particle space `H`,
the one-particle density matrix satisfies `Tr Γ = j ‖f‖²`. -/
lemma trace_oneRDM_eq [FiniteDimensional ℂ H] {f : Ej} {Γ : H →L[ℂ] H} (hΓ : IsOneRDM C f Γ) :
    LinearMap.trace ℂ H Γ.toLinearMap = (j : ℂ) * ((‖f‖ : ℂ) ^ 2) := by
  let b := stdOrthonormalBasis ℂ H
  have h1 : (1 : H →L[ℂ] H) = ∑ α, InnerProductSpace.rankOne ℂ (b α) (b α) := by
    ext v
    rw [one_apply_eq_self, sum_apply]
    simp_rw [InnerProductSpace.rankOne_apply]
    simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr v).symm
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  calc ∑ α, Matrix.diag (LinearMap.toMatrix b.toBasis b.toBasis Γ.toLinearMap) α
      = ∑ α, ⟪b α, Γ (b α)⟫_ℂ := by
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.repr_apply_apply]
        rfl
    _ = ∑ α, ⟪f, C.oneBody (InnerProductSpace.rankOne ℂ (b α) (b α)) f⟫_ℂ :=
        Finset.sum_congr rfl fun α _ => hΓ (b α) (b α)
    _ = ⟪f, C.oneBody (1 : H →L[ℂ] H) f⟫_ℂ := by
        rw [h1, C.oneBody_finset_sum, sum_apply, inner_sum]
    _ = (j : ℂ) * ((‖f‖ : ℂ) ^ 2) := by
        rw [C.oneBody_one, smul_apply, one_apply_eq_self,
          inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp

lemma trace_oneRDM_eq_of_norm_one [FiniteDimensional ℂ H] {f : Ej} (hf1 : ‖f‖ = 1)
    {Γ : H →L[ℂ] H} (hΓ : IsOneRDM C f Γ) :
    LinearMap.trace ℂ H Γ.toLinearMap = (j : ℂ) := by
  rw [trace_oneRDM_eq hΓ, hf1]
  simp

/-- For any `Γ` satisfying `IsOneRDM C f Γ` and rank-`j` projection `P`,
`Re Tr(P Γ) = Re ⟪f, S(P) f⟫`. -/
lemma projTraceRe_eq_re_inner_oneBody {f : Ej} {Γ P : H →L[ℂ] H}
    (hΓ : IsOneRDM C f Γ) (hP : IsRankProj j P) :
    projTraceRe P Γ = RCLike.re ⟪f, C.oneBody P f⟫_ℂ := by
  rcases (isRankProj_iff_exists_orthonormal j P).mp hP with ⟨e, he, rfl⟩
  rw [projTraceRe_eq_sum_orthonormal he rfl Γ]
  unfold rankProj
  rw [C.oneBody_finset_sum, sum_apply, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hΓ (e i) (e i)]

/-- Fundamental occupation identity: for a unit vector `f` with 1-RDM `Γ` and rank-`j` projection `P`,
`n_out = j - Re Tr(P Γ) = Re ⟪f, S(1 - P) f⟫`. -/
lemma nOut_eq_re_inner_oneBody_compl {f : Ej} (hf1 : ‖f‖ = 1) {Γ P : H →L[ℂ] H}
    (hΓ : IsOneRDM C f Γ) (hP : IsRankProj j P) :
    nOut j P Γ = RCLike.re ⟪f, C.oneBody (1 - P) f⟫_ℂ := by
  unfold nOut
  rw [projTraceRe_eq_re_inner_oneBody hΓ hP, C.oneBody_sub, C.oneBody_one,
    sub_apply, smul_apply, one_apply_eq_self,
    inner_sub_right, map_sub, inner_smul_right, inner_self_eq_norm_sq_to_K, hf1]
  simp

lemma nOut_nonneg {f : Ej} (hf1 : ‖f‖ = 1) {Γ P : H →L[ℂ] H}
    (hΓ : IsOneRDM C f Γ) (hP : IsRankProj j P) :
    0 ≤ nOut j P Γ := by
  rw [nOut_eq_re_inner_oneBody_compl hf1 hΓ hP]
  exact C.re_inner_oneBody_nonneg (IsStarProjection.nonneg hP.1.one_sub) f

lemma nOut_le_rank {f : Ej} {Γ P : H →L[ℂ] H}
    (hΓ : IsOneRDM C f Γ) (hP : IsRankProj j P) :
    nOut j P Γ ≤ (j : ℝ) := by
  unfold nOut
  have h0 : 0 ≤ RCLike.re ⟪f, C.oneBody P f⟫_ℂ :=
    C.re_inner_oneBody_nonneg (IsStarProjection.nonneg hP.1) f
  rw [projTraceRe_eq_re_inner_oneBody hΓ hP]
  linarith

/-- Empty-orbital sum identity on a unit antisymmetric `j`-particle vector: for an orthonormal
basis `e : Fin j → H` of `P = rankProj e`, `∑_{i=1}^j ‖a†(e_i) (embed f)‖² = Re ⟪f, S(1 - P) f⟫`. -/
lemma sum_norm_create_sq_eq (A : AntisymCARRep C R) {e : Fin j → H} (he : Orthonormal ℂ e)
    {f : Ej} (hf : f ∈ A.sector) (hf1 : ‖f‖ = 1) :
    ∑ i : Fin j, ‖R.create (e i) (A.embed ⟨f, hf⟩)‖ ^ 2 =
      RCLike.re ⟪f, C.oneBody (1 - rankProj e) f⟫_ℂ := by
  set ψ : F := A.embed ⟨f, hf⟩
  have hψ1 : ‖ψ‖ = 1 := by
    rw [LinearIsometry.norm_map]
    exact hf1
  have hterm : ∀ i : Fin j, ‖R.create (e i) ψ‖ ^ 2 =
      1 - RCLike.re ⟪f, C.oneBody (InnerProductSpace.rankOne ℂ (e i) (e i)) f⟫_ℂ := by
    intro i
    have hcar := R.norm_create_sq_add_norm_annihilate_sq (e i) ψ
    rw [he.1 i, hψ1, one_pow, mul_one] at hcar
    have hann : ‖R.annihilate (e i) ψ‖ ^ 2 =
        RCLike.re ⟪f, C.oneBody (InnerProductSpace.rankOne ℂ (e i) (e i)) f⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have h1 : ⟪R.annihilate (e i) ψ, R.annihilate (e i) ψ⟫_ℂ =
          ⟪ψ, R.create (e i) (R.annihilate (e i) ψ)⟫_ℂ := by
        change ⟪(R.create (e i)).adjoint ψ, R.annihilate (e i) ψ⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_left]
      rw [h1, ← A.embed_oneBody_rankOne (e i) (e i) ⟨f, hf⟩, LinearIsometry.inner_map_map]
      rfl
    linarith
  calc ∑ i : Fin j, ‖R.create (e i) ψ‖ ^ 2
      = ∑ i : Fin j, (1 - RCLike.re ⟪f, C.oneBody (InnerProductSpace.rankOne ℂ (e i) (e i)) f⟫_ℂ) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = (j : ℝ) - RCLike.re ⟪f, C.oneBody (rankProj e) f⟫_ℂ := by
        rw [Finset.sum_sub_distrib]
        unfold rankProj
        rw [C.oneBody_finset_sum, sum_apply, inner_sum, map_sum]
        simp
    _ = RCLike.re ⟪f, C.oneBody (1 - rankProj e) f⟫_ℂ := by
        rw [C.oneBody_sub, C.oneBody_one, sub_apply, smul_apply,
          one_apply_eq_self, inner_sub_right, map_sub, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hf1]
        simp

/-- CAR normal-ordering identity for `(S(P T) - Tr(P T)) f` in the CAR space `F`:
`embed ((S(P T) - Tr(P T)) f) = - ∑_{i=1}^j a(T e_i) a†(e_i) (embed f)`. -/
lemma embed_oneBody_proj_mul_sub_trace (A : AntisymCARRep C R) {e : Fin j → H}
    (he : Orthonormal ℂ e) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {f : Ej} (hf : f ∈ A.sector) :
    let P := rankProj e
    let g := (C.oneBody (P * T) - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f
    have hg : g ∈ A.sector :=
      Submodule.sub_mem _ (A.oneBody_mem (P * T) hf) (Submodule.smul_mem _ _ hf)
    A.embed ⟨g, hg⟩ =
      -∑ i : Fin j, R.annihilate (T (e i)) (R.create (e i) (A.embed ⟨f, hf⟩)) := by
  intro P g hg
  set ψ : F := A.embed ⟨f, hf⟩
  have hPT : P * T = ∑ i : Fin j, InnerProductSpace.rankOne ℂ (e i) (T (e i)) :=
    rankProj_mul_of_isSelfAdjoint e hT
  have htr : ((projTraceRe P T : ℝ) : ℂ) = ∑ i : Fin j, ⟪T (e i), e i⟫_ℂ := by
    rw [ofReal_projTraceRe_eq_projTrace (isRankProj_rankProj he) hT,
      projTrace_eq_sum_orthonormal he rfl T]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hT_adj : T.adjoint = T := hT
    rw [← ContinuousLinearMap.adjoint_inner_left, hT_adj]
  have hB : A.embed ⟨C.oneBody (P * T) f, A.oneBody_mem (P * T) hf⟩ =
      ∑ i : Fin j, R.create (e i) (R.annihilate (T (e i)) ψ) := by
    have hsum_sec : (⟨C.oneBody (P * T) f, A.oneBody_mem (P * T) hf⟩ : A.sector) =
        ∑ i : Fin j, ⟨C.oneBody (InnerProductSpace.rankOne ℂ (e i) (T (e i))) f,
          A.oneBody_mem _ hf⟩ := by
      ext1
      change C.oneBody (P * T) f =
        (∑ i : Fin j, (⟨C.oneBody (InnerProductSpace.rankOne ℂ (e i) (T (e i))) f,
          A.oneBody_mem _ hf⟩ : A.sector)).1
      rw [hPT, C.oneBody_finset_sum, sum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [hsum_sec, map_sum]
    exact Finset.sum_congr rfl fun i _ => A.embed_oneBody_rankOne (e i) (T (e i)) ⟨f, hf⟩
  have hg_split : (⟨g, hg⟩ : A.sector) =
      ⟨C.oneBody (P * T) f, A.oneBody_mem (P * T) hf⟩ -
        (projTraceRe P T : ℂ) • ⟨f, hf⟩ := by
    ext1
    simp [g]
  rw [hg_split, map_sub, map_smul, hB, htr, Finset.sum_smul, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcar := ContinuousLinearMap.ext_iff.mp (R.anticomm (T (e i)) (e i)) ψ
  change R.annihilate (T (e i)) (R.create (e i) ψ) +
      R.create (e i) (R.annihilate (T (e i)) ψ) = ⟪T (e i), e i⟫_ℂ • ψ at hcar
  rw [← hcar]
  abel

/-- **Step B**: for a rank-`j` orthogonal projection `P`, positive contraction `T`, and unit
antisymmetric `j`-particle vector `f`, CAR yields
`‖(S(P T) - Re Tr(P T)) f‖² ≤ j Re ⟪f, S(1 - P) f⟫`. -/
lemma norm_sq_oneBody_proj_mul_sub_trace_le (A : AntisymCARRep C R) {P T : H →L[ℂ] H}
    (hP : IsRankProj j P) (hT : IsPosContraction T) {f : Ej} (hf : f ∈ A.sector)
    (hf1 : ‖f‖ = 1) :
    ‖(C.oneBody (P * T) - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f‖ ^ 2 ≤
      (j : ℝ) * RCLike.re ⟪f, C.oneBody (1 - P) f⟫_ℂ := by
  rcases (isRankProj_iff_exists_orthonormal j P).mp hP with ⟨e, he, rfl⟩
  set ψ : F := A.embed ⟨f, hf⟩
  set g : Ej := (C.oneBody (rankProj e * T) - (projTraceRe (rankProj e) T : ℂ) • 1) f
  have hg : g ∈ A.sector :=
    Submodule.sub_mem _ (A.oneBody_mem (rankProj e * T) hf) (Submodule.smul_mem _ _ hf)
  have hembed := A.embed_oneBody_proj_mul_sub_trace he hT.isSelfAdjoint hf
  have hnorm : ‖g‖ ^ 2 =
      ‖∑ i : Fin j, R.annihilate (T (e i)) (R.create (e i) ψ)‖ ^ 2 := by
    have h1 : ‖g‖ = ‖A.embed ⟨g, hg⟩‖ := (A.embed.norm_map ⟨g, hg⟩).symm
    rw [h1, hembed, norm_neg]
  rw [hnorm]
  refine (norm_sum_fin_sq_le _).trans ?_
  rw [← A.sum_norm_create_sq_eq he hf hf1]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg j)
  have h1 : ‖R.annihilate (T (e i)) (R.create (e i) ψ)‖ ≤
      ‖T (e i)‖ * ‖R.create (e i) ψ‖ :=
    R.norm_annihilate_apply_le (T (e i)) (R.create (e i) ψ)
  have h2 : ‖T (e i)‖ ≤ 1 := by
    calc ‖T (e i)‖ ≤ ‖e i‖ := hT.norm_apply_le (e i)
      _ = 1 := he.1 i
  have h3 : ‖R.annihilate (T (e i)) (R.create (e i) ψ)‖ ≤ ‖R.create (e i) ψ‖ := by
    calc ‖R.annihilate (T (e i)) (R.create (e i) ψ)‖
        ≤ ‖T (e i)‖ * ‖R.create (e i) ψ‖ := h1
      _ ≤ 1 * ‖R.create (e i) ψ‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖R.create (e i) ψ‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-- **Standalone Second-Moment Bound (sharper two-radical form)**:
for a rank-`j` projection `P`, positive contraction `T`, and unit antisymmetric `j`-particle
vector `f` with `n = Re ⟪f, S(1 - P) f⟫`,
`‖(S(T) - Re Tr(P T)) f‖ ≤ √(j n) + √(j (n + 1))`. -/
theorem norm_oneBody_sub_projTrace_le_add_sqrt (A : AntisymCARRep C R) {P T : H →L[ℂ] H}
    (hP : IsRankProj j P) (hT : IsPosContraction T) {f : Ej} (hf : f ∈ A.sector)
    (hf1 : ‖f‖ = 1) :
    let n := RCLike.re ⟪f, C.oneBody (1 - P) f⟫_ℂ
    ‖(C.oneBody T - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f‖ ≤
      Real.sqrt ((j : ℝ) * n) + Real.sqrt ((j : ℝ) * (n + 1)) := by
  intro n
  have hdecomp : (C.oneBody T - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f =
      (C.oneBody (P * T) - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f +
        C.oneBody ((1 - P) * T) f := by
    have hTsplit : T = P * T + (1 - P) * T := by noncomm_ring
    have hS : C.oneBody T = C.oneBody (P * T) + C.oneBody ((1 - P) * T) := by
      nth_rw 1 [hTsplit]
      exact C.oneBody_add (P * T) ((1 - P) * T)
    rw [hS, sub_apply, add_apply, sub_apply]
    abel
  have hB : ‖(C.oneBody (P * T) - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f‖ ≤
      Real.sqrt ((j : ℝ) * n) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (A.norm_sq_oneBody_proj_mul_sub_trace_le hP hT hf hf1)
  have hAstar : ‖C.oneBody ((1 - P) * T) f‖ ≤ Real.sqrt ((j : ℝ) * (n + 1)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    have hc := C.norm_sq_oneBody_compl_mul_le hP.1 hT f
    rw [hf1, one_pow] at hc
    exact Real.sqrt_le_sqrt hc
  rw [hdecomp]
  exact (norm_add_le _ _).trans (add_le_add hB hAstar)

/-- **Standalone Second-Moment Bound**:
for a rank-`j` projection `P`, positive contraction `T`, and unit antisymmetric `j`-particle
vector `f` with `n = Re ⟪f, S(1 - P) f⟫`,
`‖(S(T) - Re Tr(P T)) f‖ ≤ 2 √(j (n + 1))`. -/
theorem norm_oneBody_sub_projTrace_le (A : AntisymCARRep C R) {P T : H →L[ℂ] H}
    (hP : IsRankProj j P) (hT : IsPosContraction T) {f : Ej} (hf : f ∈ A.sector)
    (hf1 : ‖f‖ = 1) :
    let n := RCLike.re ⟪f, C.oneBody (1 - P) f⟫_ℂ
    ‖(C.oneBody T - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f‖ ≤
      2 * Real.sqrt ((j : ℝ) * (n + 1)) := by
  intro n
  have h1 := A.norm_oneBody_sub_projTrace_le_add_sqrt hP hT hf hf1
  have hle : Real.sqrt ((j : ℝ) * n) ≤ Real.sqrt ((j : ℝ) * (n + 1)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j))
  linarith

/-- Standalone second-moment bound in terms of the one-particle density matrix `Γ`:
`‖(S(T) - Re Tr(P T)) f‖ ≤ 2 √(j (n_out + 1))`. -/
theorem norm_oneBody_sub_projTrace_le_of_isOneRDM (A : AntisymCARRep C R) {P T Γ : H →L[ℂ] H}
    (hP : IsRankProj j P) (hT : IsPosContraction T) {f : Ej} (hf : f ∈ A.sector)
    (hf1 : ‖f‖ = 1) (hΓ : IsOneRDM C f Γ) :
    ‖(C.oneBody T - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f‖ ≤
      2 * Real.sqrt ((j : ℝ) * (nOut j P Γ + 1)) := by
  have h := A.norm_oneBody_sub_projTrace_le hP hT hf hf1
  dsimp only at h
  rwa [← nOut_eq_re_inner_oneBody_compl hf1 hΓ hP] at h

/-- Squared standalone second-moment bound in terms of `nOut j P Γ`:
`‖(S(T) - Re Tr(P T)) f‖² ≤ 4 j (n_out + 1)`. -/
theorem norm_sq_oneBody_sub_projTrace_le_of_isOneRDM (A : AntisymCARRep C R) {P T Γ : H →L[ℂ] H}
    (hP : IsRankProj j P) (hT : IsPosContraction T) {f : Ej} (hf : f ∈ A.sector)
    (hf1 : ‖f‖ = 1) (hΓ : IsOneRDM C f Γ) :
    ‖(C.oneBody T - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f‖ ^ 2 ≤
      4 * ((j : ℝ) * (nOut j P Γ + 1)) := by
  have hn_nn : 0 ≤ nOut j P Γ := nOut_nonneg hf1 hΓ hP
  have h := A.norm_oneBody_sub_projTrace_le_of_isOneRDM hP hT hf hf1 hΓ
  have hsq : ‖(C.oneBody T - (projTraceRe P T : ℂ) • (1 : Ej →L[ℂ] Ej)) f‖ ^ 2 ≤
      (2 * Real.sqrt ((j : ℝ) * (nOut j P Γ + 1))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  have hrhs : (2 * Real.sqrt ((j : ℝ) * (nOut j P Γ + 1))) ^ 2 =
      4 * ((j : ℝ) * (nOut j P Γ + 1)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rwa [hrhs] at hsq

end AntisymCARRep

end AntisymSecondMoment

end RoundDrop.Number
