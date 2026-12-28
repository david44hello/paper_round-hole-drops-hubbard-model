-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.NumberPosition

/-!
# Concrete Hilbert-space realization of the CAR, tensor, and position structures

For any finite one-particle configuration space `X` (`[Fintype X] [DecidableEq X]`) and any complex
Hilbert space of values `Val` (`[NormedAddCommGroup Val] [InnerProductSpace ℂ Val] [CompleteSpace Val]`),
this module constructs from scratch, with zero unproved structural assumptions:

1. `finiteCoordTensor X Val j : OneCoordTensor (OneParticle X) j (ManyBody X Val j)`
2. `finitePermTensor X Val j : PermTensor (finiteCoordTensor X Val j)`
3. `finiteCARRep X Val : CARRep (OneParticle X) (FockVal X Val)`
4. `finiteAntisymCARRep X Val j : AntisymCARRep (finiteCoordTensor X Val j) (finiteCARRep X Val)`
5. `finitePositionCalculus X : PositionCalculus (OneParticle X) X`
6. `finitePositionReadout X Val j : PositionReadout ... Measure.count Val`

As an immediate corollary, `concrete_finite_lemma_7_2` gives a completely self-contained,
assumption-free statement of Lemma 7.2 for normalized antisymmetric `Val`-valued functions of `j`
variables on `X`, simultaneously demonstrating non-vacuity and mutual consistency of all structural
definitions in `RoundDrop.Number`.
-/

@[expose] public section

noncomputable section

attribute [-instance] CStarModule.toInner

namespace RoundDrop.Number

open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexOrder ENNReal

section CombinatorialEquivs

/-- Convert `(s : ℤ) • v` to `((s : ℤ) : ℂ) • v` for any sign `s : ℤˣ`. -/
lemma unit_zsmul_eq_smul {E : Type*} [AddCommGroup E] [Module ℂ E] (s : ℤˣ) (v : E) :
    (s : ℤ) • v = ((s : ℤ) : ℂ) • v := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- Splitting an `(m + 1)`-tuple into its head and tail. -/
def consEquiv (X : Type*) (m : ℕ) : X × (Fin m → X) ≃ (Fin (m + 1) → X) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv z := Fin.cons_self_tail z

/-- Involution swapping the `r`-th coordinate of `x : Fin j → X` with `y : X`. -/
def swapCoordEquiv (X : Type*) {j : ℕ} (r : Fin j) :
    (Fin j → X) × X ≃ (Fin j → X) × X where
  toFun p := (Function.update p.1 r p.2, p.1 r)
  invFun p := (Function.update p.1 r p.2, p.1 r)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp

/-- Bijection on `m`-tuples induced by precomposition with `σ : Equiv.Perm (Fin m)`. -/
def reindexTupleEquiv (X : Type*) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Fin m → X) ≃ (Fin m → X) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

lemma update_comp_perm {X : Type*} {j : ℕ} (σ : Equiv.Perm (Fin j)) (r : Fin j)
    (x : Fin j → X) (y : X) :
    Function.update x (σ r) y ∘ σ = Function.update (x ∘ σ) r y := by
  ext s
  by_cases hs : s = r
  · subst hs
    simp
  · have hσ : σ s ≠ σ r := σ.injective.ne hs
    simp [hs, hσ]

lemma cons_tail_eq_update_zero {X : Type*} {m : ℕ} (z : Fin (m + 1) → X) (y : X) :
    Fin.cons y (Fin.tail z) = Function.update z 0 y := by
  ext i
  refine Fin.cases ?_ (fun s => ?_) i
  · simp
  · simp [Fin.tail]

lemma update_cons_zero {X : Type*} {m : ℕ} (y₁ y₂ : X) (x : Fin m → X) :
    Function.update (Fin.cons y₁ x : Fin (m + 1) → X) 0 y₂ =
      (Fin.cons y₂ x : Fin (m + 1) → X) := by
  ext i
  refine Fin.cases ?_ (fun s => ?_) i
  · simp
  · simp

lemma cons_comp_decomposeFin_zero {X : Type*} {m : ℕ} (y : X) (x : Fin m → X)
    (τ : Equiv.Perm (Fin m)) :
    Fin.cons y x ∘ Equiv.Perm.decomposeFin.symm (0, τ) = Fin.cons y (x ∘ τ) := by
  ext i
  refine Fin.cases ?_ (fun s => ?_) i
  · simp
  · simp

lemma tail_comp_decomposeFin_zero {X : Type*} {m : ℕ} (z : Fin (m + 1) → X)
    (τ : Equiv.Perm (Fin m)) :
    Fin.tail (z ∘ Equiv.Perm.decomposeFin.symm (0, τ)) = Fin.tail z ∘ τ := by
  ext s
  simp [Fin.tail]

lemma tail_comp_decomposeFin_succ {X : Type*} {m : ℕ} (z : Fin (m + 1) → X)
    (r : Fin m) (τ : Equiv.Perm (Fin m)) :
    Fin.tail (z ∘ Equiv.Perm.decomposeFin.symm (r.succ, τ)) =
      Function.update (Fin.tail z) r (z 0) ∘ τ := by
  ext s
  simp only [Fin.tail, Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
  by_cases h : τ s = r
  · rw [h, Equiv.swap_apply_right, Function.update_self]
  · have hne : (τ s).succ ≠ r.succ := (Fin.succ_injective m).ne h
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne, Function.update_of_ne h]
    rfl

end CombinatorialEquivs

/-- The finite-dimensional one-particle Hilbert space `ℓ²(X; ℂ)`. -/
abbrev OneParticle (X : Type*) : Type _ :=
  EuclideanSpace ℂ X

/-- The `m`-particle Hilbert space `ℓ²(X^m; Val)` of functions `(Fin m → X) → Val`. -/
abbrev ManyBody (X : Type*) (Val : Type*) (m : ℕ) : Type _ :=
  PiLp 2 (fun _ : (Fin m → X) => Val)

lemma norm_apply_le_norm_manyBody {X : Type*} [Fintype X] {Val : Type*}
    [NormedAddCommGroup Val] {m : ℕ} (g : ManyBody X Val m) (x : Fin m → X) :
    ‖g x‖ ≤ ‖g‖ := by
  have hsq : ‖g x‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun z _ => sq_nonneg ‖g z‖) (Finset.mem_univ x)
  nlinarith [norm_nonneg (g x), norm_nonneg g]

section OneParticleMatrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Standard basis vector `δ_x` in `OneParticle X`. -/
def delta (x : X) : OneParticle X :=
  EuclideanSpace.single x (1 : ℂ)

omit [Fintype X] in
lemma delta_apply (x y : X) :
    delta x y = if y = x then 1 else 0 := by
  change Pi.single (M := fun _ : X => ℂ) x (1 : ℂ) y = if y = x then 1 else 0
  by_cases h : y = x
  · subst h; simp
  · simp [h]

lemma inner_delta_left (x : X) (u : OneParticle X) :
    ⟪delta x, u⟫_ℂ = u x := by
  simp [delta, EuclideanSpace.inner_single_left]

lemma oneParticle_eq_sum_delta (u : OneParticle X) :
    u = ∑ y : X, u y • delta y := by
  ext x
  have hsum : (∑ y : X, u y • delta y) x = ∑ y : X, u y * delta y x := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [hsum, Finset.sum_eq_single x]
  · simp [delta_apply]
  · intro y _ hy
    simp [delta_apply, Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- Matrix element `A_{x, y} = ⟪δ_x, A δ_y⟫` of a one-particle operator `A`. -/
def matElem (A : OneParticle X →L[ℂ] OneParticle X) (x y : X) : ℂ :=
  ⟪delta x, A (delta y)⟫_ℂ

lemma matElem_one (x y : X) :
    matElem (1 : OneParticle X →L[ℂ] OneParticle X) x y = if x = y then 1 else 0 := by
  rw [matElem, one_apply_eq_self, inner_delta_left, delta_apply]

lemma matElem_add (A B : OneParticle X →L[ℂ] OneParticle X) (x y : X) :
    matElem (A + B) x y = matElem A x y + matElem B x y := by
  rw [matElem, add_apply, inner_add_right]
  rfl

lemma matElem_smul (c : ℂ) (A : OneParticle X →L[ℂ] OneParticle X) (x y : X) :
    matElem (c • A) x y = c * matElem A x y := by
  rw [matElem, smul_apply, inner_smul_right]
  rfl

lemma matElem_star (A : OneParticle X →L[ℂ] OneParticle X) (x y : X) :
    matElem (star A) x y = starRingEnd ℂ (matElem A y x) := by
  unfold matElem
  change ⟪delta x, A.adjoint (delta y)⟫_ℂ = starRingEnd ℂ ⟪delta y, A (delta x)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

lemma matElem_mul (A B : OneParticle X →L[ℂ] OneParticle X) (x z : X) :
    matElem (A * B) x z = ∑ y : X, matElem A x y * matElem B y z := by
  unfold matElem
  have hBz : B (delta z) = ∑ y : X, (B (delta z) y) • delta y :=
    oneParticle_eq_sum_delta (B (delta z))
  change ⟪delta x, A (B (delta z))⟫_ℂ = _
  nth_rw 1 [hBz]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, inner_smul_right, inner_delta_left, inner_delta_left, mul_comm]

lemma matElem_rankOne (u v : OneParticle X) (x y : X) :
    matElem (InnerProductSpace.rankOne ℂ u v) x y = u x * starRingEnd ℂ (v y) := by
  unfold matElem
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_delta_left,
    ← inner_conj_symm, inner_delta_left, mul_comm]

end OneParticleMatrix

/-! ### Concrete `OneCoordTensor`, `PermTensor`, `CARRep`, and `AntisymCARRep` -/

section ConcreteManyBody

variable (X : Type*) [Fintype X] [DecidableEq X]
variable (Val : Type*) [NormedAddCommGroup Val] [InnerProductSpace ℂ Val] [CompleteSpace Val]

/-- Underlying linear map for a one-particle operator `A` acting on coordinate `r` of `ManyBody`. -/
def coordLinear {j : ℕ} (r : Fin j) (A : OneParticle X →L[ℂ] OneParticle X) :
    ManyBody X Val j →ₗ[ℂ] ManyBody X Val j where
  toFun g := WithLp.toLp 2 fun x => ∑ y : X, matElem A (x r) y • g (Function.update x r y)
  map_add' g₁ g₂ := by
    ext x
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    ext x
    simp [Finset.smul_sum, smul_comm c]

omit [CompleteSpace Val] in
lemma coordLinear_bound {j : ℕ} (r : Fin j) (A : OneParticle X →L[ℂ] OneParticle X)
    (g : ManyBody X Val j) :
    ‖coordLinear X Val r A g‖ ≤
      ((Fintype.card (Fin j → X) : ℝ) * ∑ y : X, ∑ z : X, ‖matElem A y z‖) * ‖g‖ := by
  set M : ℝ := ∑ y : X, ∑ z : X, ‖matElem A y z‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpt : ∀ x : Fin j → X, ‖(coordLinear X Val r A g) x‖ ≤ M * ‖g‖ := by
    intro x
    calc ‖∑ z : X, matElem A (x r) z • g (Function.update x r z)‖
        ≤ ∑ z : X, ‖matElem A (x r) z • g (Function.update x r z)‖ := norm_sum_le _ _
      _ ≤ ∑ z : X, ‖matElem A (x r) z‖ * ‖g‖ := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_apply_le_norm_manyBody g _) (norm_nonneg _)
      _ = (∑ z : X, ‖matElem A (x r) z‖) * ‖g‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ M * ‖g‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg g)
          exact Finset.single_le_sum
            (fun y _ => Finset.sum_nonneg fun z _ => norm_nonneg (matElem A y z))
            (Finset.mem_univ (x r))
  have hsq : ‖coordLinear X Val r A g‖ ^ 2 ≤
      ((Fintype.card (Fin j → X) : ℝ) * M * ‖g‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ x : Fin j → X, ‖(coordLinear X Val r A g) x‖ ^ 2
        ≤ ∑ _x : Fin j → X, (M * ‖g‖) ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2
      _ = (Fintype.card (Fin j → X) : ℝ) * (M * ‖g‖) ^ 2 := by simp
      _ ≤ ((Fintype.card (Fin j → X) : ℝ) * M * ‖g‖) ^ 2 := by
          by_cases hc : Fintype.card (Fin j → X) = 0
          · simp [hc]
          · have hc1 : (1 : ℝ) ≤ (Fintype.card (Fin j → X) : ℝ) := by
              exact_mod_cast Nat.pos_of_ne_zero hc
            have hle : (Fintype.card (Fin j → X) : ℝ) ≤ (Fintype.card (Fin j → X) : ℝ) ^ 2 := by
              nlinarith
            calc (Fintype.card (Fin j → X) : ℝ) * (M * ‖g‖) ^ 2
                ≤ (Fintype.card (Fin j → X) : ℝ) ^ 2 * (M * ‖g‖) ^ 2 :=
                  mul_le_mul_of_nonneg_right hle (sq_nonneg _)
              _ = ((Fintype.card (Fin j → X) : ℝ) * M * ‖g‖) ^ 2 := by ring
  have hnn : 0 ≤ (Fintype.card (Fin j → X) : ℝ) * M * ‖g‖ := by positivity
  nlinarith [norm_nonneg (coordLinear X Val r A g)]

/-- Bounded operator on `ManyBody X Val j` applying `A` to the `r`-th coordinate. -/
def coordCLM {j : ℕ} (r : Fin j) (A : OneParticle X →L[ℂ] OneParticle X) :
    ManyBody X Val j →L[ℂ] ManyBody X Val j :=
  (coordLinear X Val r A).mkContinuous
    ((Fintype.card (Fin j → X) : ℝ) * ∑ y : X, ∑ z : X, ‖matElem A y z‖)
    (coordLinear_bound X Val r A)

omit [CompleteSpace Val] in
lemma coordCLM_apply {j : ℕ} (r : Fin j) (A : OneParticle X →L[ℂ] OneParticle X)
    (g : ManyBody X Val j) (x : Fin j → X) :
    coordCLM X Val r A g x = ∑ y : X, matElem A (x r) y • g (Function.update x r y) := rfl

omit [CompleteSpace Val] in
lemma coordCLM_one {j : ℕ} (r : Fin j) :
    coordCLM X Val r 1 = 1 := by
  ext g x : 2
  rw [coordCLM_apply, one_apply_eq_self]
  simp_rw [matElem_one]
  rw [Finset.sum_eq_single (x r)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ (x r)) h

omit [CompleteSpace Val] in
lemma coordCLM_zero {j : ℕ} (r : Fin j) :
    coordCLM X Val r 0 = 0 := by
  ext g x : 2
  simp [coordCLM_apply, matElem]

omit [CompleteSpace Val] in
lemma coordCLM_add {j : ℕ} (r : Fin j) (A B : OneParticle X →L[ℂ] OneParticle X) :
    coordCLM X Val r (A + B) = coordCLM X Val r A + coordCLM X Val r B := by
  ext g x : 2
  simp [coordCLM_apply, matElem_add, add_smul, Finset.sum_add_distrib]

omit [CompleteSpace Val] in
lemma coordCLM_smul {j : ℕ} (r : Fin j) (c : ℂ) (A : OneParticle X →L[ℂ] OneParticle X) :
    coordCLM X Val r (c • A) = c • coordCLM X Val r A := by
  ext g x : 2
  simp [coordCLM_apply, matElem_smul, mul_smul, Finset.smul_sum]

omit [CompleteSpace Val] in
lemma coordCLM_mul {j : ℕ} (r : Fin j) (A B : OneParticle X →L[ℂ] OneParticle X) :
    coordCLM X Val r (A * B) = coordCLM X Val r A * coordCLM X Val r B := by
  ext g x : 2
  change coordCLM X Val r (A * B) g x = coordCLM X Val r A (coordCLM X Val r B g) x
  simp_rw [coordCLM_apply, matElem_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [Function.update_self, Function.update_idem, Finset.smul_sum, smul_smul]

lemma coordCLM_star {j : ℕ} (r : Fin j) (A : OneParticle X →L[ℂ] OneParticle X) :
    coordCLM X Val r (star A) = star (coordCLM X Val r A) := by
  change coordCLM X Val r (star A) = (coordCLM X Val r A).adjoint
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g₁ g₂
  simp only [PiLp.inner_apply, coordCLM_apply, matElem_star, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, starRingEnd_self_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let F : (Fin j → X) × X → ℂ := fun q =>
    matElem A (q.1 r) q.2 * ⟪g₁ q.1, g₂ (Function.update q.1 r q.2)⟫_ℂ
  calc ∑ p : (Fin j → X) × X,
          matElem A p.2 (p.1 r) * ⟪g₁ (Function.update p.1 r p.2), g₂ p.1⟫_ℂ
      = ∑ p : (Fin j → X) × X, F (swapCoordEquiv X r p) := by
        refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
        simp [F, swapCoordEquiv]
    _ = ∑ q : (Fin j → X) × X, F q := Equiv.sum_comp (swapCoordEquiv X r) F

omit [CompleteSpace Val] in
lemma coordCLM_comm {j : ℕ} {r s : Fin j} (hrs : r ≠ s)
    (A B : OneParticle X →L[ℂ] OneParticle X) :
    coordCLM X Val r A * coordCLM X Val s B = coordCLM X Val s B * coordCLM X Val r A := by
  ext g x : 2
  change coordCLM X Val r A (coordCLM X Val s B g) x = coordCLM X Val s B (coordCLM X Val r A g) x
  simp_rw [coordCLM_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Function.update_of_ne hrs.symm, Function.update_of_ne hrs, smul_comm,
    Function.update_comm hrs]

omit [CompleteSpace Val] in
lemma coordCLM_algebraMap {j : ℕ} (r : Fin j) (c : ℂ) :
    coordCLM X Val r (algebraMap ℂ (OneParticle X →L[ℂ] OneParticle X) c) =
      algebraMap ℂ (ManyBody X Val j →L[ℂ] ManyBody X Val j) c := by
  rw [Algebra.algebraMap_eq_smul_one, coordCLM_smul, coordCLM_one,
    Algebra.algebraMap_eq_smul_one]

/-- Unital `⋆`-algebra homomorphism `A ↦ A^{(r)}` on `ManyBody X Val j`. -/
def coordStarAlgHom {j : ℕ} (r : Fin j) :
    (OneParticle X →L[ℂ] OneParticle X) →⋆ₐ[ℂ] (ManyBody X Val j →L[ℂ] ManyBody X Val j) where
  toFun := coordCLM X Val r
  map_one' := coordCLM_one X Val r
  map_mul' := coordCLM_mul X Val r
  map_zero' := coordCLM_zero X Val r
  map_add' := coordCLM_add X Val r
  commutes' := coordCLM_algebraMap X Val r
  map_star' := coordCLM_star X Val r

/-- Concrete `OneCoordTensor` instance on `ManyBody X Val j = ℓ²(X^j; Val)`. -/
def finiteCoordTensor (j : ℕ) :
    OneCoordTensor (OneParticle X) j (ManyBody X Val j) where
  coord := coordStarAlgHom X Val
  coord_comm hrs A B := coordCLM_comm X Val hrs A B

/-- Unitary action of `σ : Equiv.Perm (Fin m)` on `ManyBody X Val m` by `(perm σ g) x = g (x ∘ σ)`. -/
def permManyBody {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ManyBody X Val m ≃ₗᵢ[ℂ] ManyBody X Val m where
  toFun g := WithLp.toLp 2 fun x => g (x ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := WithLp.toLp 2 fun x => g (x ∘ σ.symm)
  left_inv g := by
    ext x
    change g ((x ∘ σ.symm) ∘ σ) = g x
    have hcomp : (x ∘ σ.symm) ∘ σ = x := by ext i; simp
    rw [hcomp]
  right_inv g := by
    ext x
    change g ((x ∘ σ) ∘ σ.symm) = g x
    have hcomp : (x ∘ σ) ∘ σ.symm = x := by ext i; simp
    rw [hcomp]
  norm_map' g := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    exact Equiv.sum_comp (reindexTupleEquiv X σ) (fun x => ‖g x‖ ^ 2)

omit [DecidableEq X] [CompleteSpace Val] in
@[simp]
lemma permManyBody_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (g : ManyBody X Val m)
    (x : Fin m → X) :
    permManyBody X Val σ g x = g (x ∘ σ) := rfl

omit [DecidableEq X] [CompleteSpace Val] in
lemma permManyBody_comp {m : ℕ} (τ σ : Equiv.Perm (Fin m)) (h : ManyBody X Val m) :
    permManyBody X Val τ (permManyBody X Val σ h) = permManyBody X Val (τ * σ) h := by
  ext x
  rfl

lemma permManyBody_coord {j : ℕ} (σ : Equiv.Perm (Fin j)) (r : Fin j)
    (A : OneParticle X →L[ℂ] OneParticle X) (g : ManyBody X Val j) :
    permManyBody X Val σ ((finiteCoordTensor X Val j).coord r A g) =
      (finiteCoordTensor X Val j).coord (σ r) A (permManyBody X Val σ g) := by
  ext x
  change ∑ y : X, matElem A (x (σ r)) y • g (Function.update (x ∘ σ) r y) =
    ∑ y : X, matElem A (x (σ r)) y • g (Function.update x (σ r) y ∘ σ)
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [update_comp_perm]

/-- Concrete `PermTensor` instance on `ManyBody X Val j`. -/
def finitePermTensor (j : ℕ) :
    PermTensor (finiteCoordTensor X Val j) where
  perm := permManyBody X Val
  perm_coord := permManyBody_coord X Val

/-- The `m`-particle antisymmetric subspace of `ManyBody X Val m`. -/
abbrev antisymSector (m : ℕ) :
    Submodule ℂ (ManyBody X Val m) :=
  (finitePermTensor X Val m).antisymSubspace

lemma isClosed_antisymSector (m : ℕ) :
    IsClosed (antisymSector X Val m : Set (ManyBody X Val m)) := by
  have heq : (antisymSector X Val m : Set (ManyBody X Val m)) =
      ⋂ σ : Equiv.Perm (Fin m),
        {g : ManyBody X Val m |
          permManyBody X Val σ g = ((Equiv.Perm.sign σ : ℤ) : ℂ) • g} := by
    ext g
    simp only [SetLike.mem_coe, PermTensor.mem_antisymSubspace_iff, Set.mem_iInter]
    change (∀ σ, permManyBody X Val σ g = (Equiv.Perm.sign σ : ℤ) • g) ↔
      ∀ σ, permManyBody X Val σ g = ((Equiv.Perm.sign σ : ℤ) : ℂ) • g
    refine forall_congr' fun σ => ?_
    rw [unit_zsmul_eq_smul]
  rw [heq]
  refine isClosed_iInter fun σ => ?_
  exact isClosed_eq (permManyBody X Val σ).continuous
    (continuous_const_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)))

instance completeSpace_antisymSector (m : ℕ) :
    CompleteSpace (antisymSector X Val m) :=
  (isClosed_antisymSector X Val m).isComplete.completeSpace_coe

/-- Pigeonhole Pauli exclusion: if `Fintype.card X < m`, every antisymmetric `m`-particle
function on `X` vanishes identically. -/
lemma antisymSector_eq_zero_of_card_lt {m : ℕ} (hm : Fintype.card X < m)
    (g : antisymSector X Val m) :
    g = 0 := by
  ext x : 2
  have hcard : Fintype.card X < Fintype.card (Fin m) := by simpa using hm
  obtain ⟨r, s, hrs, hxs⟩ := Fintype.exists_ne_map_eq_of_card_lt x hcard
  let σ : Equiv.Perm (Fin m) := Equiv.swap r s
  have hcomp : x ∘ σ = x := by
    ext i
    by_cases hir : i = r
    · subst hir
      simp [σ, hxs]
    · by_cases his : i = s
      · subst his
        simp [σ, hxs]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hir his]
  have hanti : g.1 (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) • g.1) x :=
    congr_fun (congr_arg WithLp.ofLp (g.2 σ)) x
  rw [hcomp, Equiv.Perm.sign_swap hrs] at hanti
  have hneg : g.1 x = -g.1 x := by simpa using hanti
  have htwo : (2 : ℂ) • g.1 x = 0 := by
    rw [two_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel (g.1 x)
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-! ### Antisymmetrizer and sector creation / annihilation operators -/

/-- Unprojected antisymmetrizer on `ManyBody X Val m`. -/
def antisymRawCLM (m : ℕ) : ManyBody X Val m →L[ℂ] ManyBody X Val m :=
  ((Nat.factorial m : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        (permManyBody X Val σ).toLinearIsometry.toContinuousLinearMap

omit [DecidableEq X] [CompleteSpace Val] in
lemma antisymRawCLM_apply (m : ℕ) (h : ManyBody X Val m) :
    antisymRawCLM X Val m h =
      ((Nat.factorial m : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • permManyBody X Val σ h := by
  unfold antisymRawCLM
  rw [smul_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_apply, unit_zsmul_eq_smul]
  rfl

lemma antisymRawCLM_mem (m : ℕ) (h : ManyBody X Val m) :
    antisymRawCLM X Val m h ∈ antisymSector X Val m := by
  intro τ
  change permManyBody X Val τ (antisymRawCLM X Val m h) =
    (Equiv.Perm.sign τ : ℤ) • antisymRawCLM X Val m h
  rw [antisymRawCLM_apply, map_smul, map_sum,
    unit_zsmul_eq_smul (Equiv.Perm.sign τ) _, smul_comm]
  congr 1
  rw [← unit_zsmul_eq_smul (Equiv.Perm.sign τ)]
  calc ∑ σ : Equiv.Perm (Fin m),
          permManyBody X Val τ ((Equiv.Perm.sign σ : ℤ) • permManyBody X Val σ h)
      = ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℤ) • permManyBody X Val (τ * σ) h := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [map_zsmul, permManyBody_comp]
    _ = ∑ ρ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign (τ⁻¹ * ρ) : ℤ) • permManyBody X Val ρ h := by
        refine Equiv.sum_comp (Equiv.mulLeft τ⁻¹)
          (fun σ => (Equiv.Perm.sign σ : ℤ) • permManyBody X Val (τ * σ) h) |>.symm.trans ?_
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp [Equiv.mulLeft]
    _ = (Equiv.Perm.sign τ : ℤ) •
          ∑ ρ : Equiv.Perm (Fin m), (Equiv.Perm.sign ρ : ℤ) • permManyBody X Val ρ h := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [map_mul, map_inv]
        have hinv : (Equiv.Perm.sign τ)⁻¹ = Equiv.Perm.sign τ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with ht | ht <;> simp [ht]
        rw [hinv, Units.val_mul, mul_smul]

/-- Orthogonal projection (antisymmetrizer) from `ManyBody X Val m` onto `antisymSector X Val m`. -/
def antisymProj (m : ℕ) : ManyBody X Val m →L[ℂ] antisymSector X Val m :=
  (antisymRawCLM X Val m).codRestrict (antisymSector X Val m) (antisymRawCLM_mem X Val m)

lemma antisymProj_coe_apply (m : ℕ) (h : ManyBody X Val m) :
    (antisymProj X Val m h : ManyBody X Val m) =
      ((Nat.factorial m : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • permManyBody X Val σ h :=
  antisymRawCLM_apply X Val m h

lemma inner_antisymProj_left (m : ℕ) (h : ManyBody X Val m) (g : antisymSector X Val m) :
    ⟪antisymProj X Val m h, g⟫_ℂ = ⟪h, g.1⟫_ℂ := by
  change ⟪(antisymProj X Val m h : ManyBody X Val m), g.1⟫_ℂ = ⟪h, g.1⟫_ℂ
  rw [antisymProj_coe_apply, inner_smul_left, sum_inner]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      ⟪(Equiv.Perm.sign σ : ℤ) • permManyBody X Val σ h, g.1⟫_ℂ = ⟪h, g.1⟫_ℂ := by
    intro σ
    have hiso : ⟪permManyBody X Val σ h, g.1⟫_ℂ = ⟪h, permManyBody X Val σ⁻¹ g.1⟫_ℂ := by
      have h1 := (permManyBody X Val σ⁻¹).inner_map_map (permManyBody X Val σ h) g.1
      have h2 : permManyBody X Val σ⁻¹ (permManyBody X Val σ h) = h :=
        (permManyBody X Val σ).left_inv h
      rw [h2] at h1
      exact h1.symm
    have hg : permManyBody X Val σ⁻¹ g.1 = (Equiv.Perm.sign σ⁻¹ : ℤ) • g.1 := g.2 σ⁻¹
    rw [unit_zsmul_eq_smul, inner_smul_left, hiso, hg]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · have hs' : Equiv.Perm.sign σ⁻¹ = 1 := by rw [map_inv, hs, inv_one]
      simp [hs, hs']
    · have hs' : Equiv.Perm.sign σ⁻¹ = -1 := by rw [map_inv, hs]; decide
      simp [hs, hs']
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hne : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [map_inv₀, Complex.conj_natCast, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Raw coordinate-`0` contraction `E_{m+1} → E_m` scaled by `√(m + 1)`. -/
def rawAnnihilateLinear (m : ℕ) (v : OneParticle X) :
    ManyBody X Val (m + 1) →ₗ[ℂ] ManyBody X Val m where
  toFun h := WithLp.toLp 2 fun x =>
    (Real.sqrt ((m : ℝ) + 1) : ℂ) • ∑ y : X, starRingEnd ℂ (v y) • h (Fin.cons y x)
  map_add' h₁ h₂ := by
    ext x
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c h := by
    ext x
    simp [Finset.smul_sum, smul_comm c]

omit [DecidableEq X] [CompleteSpace Val] in
lemma rawAnnihilateLinear_bound (m : ℕ) (v : OneParticle X) (h : ManyBody X Val (m + 1)) :
    ‖rawAnnihilateLinear X Val m v h‖ ≤
      (Real.sqrt ((m : ℝ) + 1) * (Fintype.card (Fin m → X) : ℝ) * ∑ y : X, ‖v y‖) * ‖h‖ := by
  set C0 : ℝ := Real.sqrt ((m : ℝ) + 1) * ∑ y : X, ‖v y‖
  have hpt : ∀ x : Fin m → X, ‖(rawAnnihilateLinear X Val m v h) x‖ ≤ C0 * ‖h‖ := by
    intro x
    change ‖(Real.sqrt ((m : ℝ) + 1) : ℂ) • ∑ y : X, starRingEnd ℂ (v y) • h (Fin.cons y x)‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsum : ‖∑ y : X, starRingEnd ℂ (v y) • h (Fin.cons y x)‖ ≤ (∑ y : X, ‖v y‖) * ‖h‖ := by
      calc ‖∑ y : X, starRingEnd ℂ (v y) • h (Fin.cons y x)‖
          ≤ ∑ y : X, ‖starRingEnd ℂ (v y) • h (Fin.cons y x)‖ := norm_sum_le _ _
        _ ≤ ∑ y : X, ‖v y‖ * ‖h‖ := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [norm_smul, RCLike.norm_conj]
            exact mul_le_mul_of_nonneg_left (norm_apply_le_norm_manyBody h _) (norm_nonneg _)
        _ = (∑ y : X, ‖v y‖) * ‖h‖ := (Finset.sum_mul _ _ _).symm
    calc Real.sqrt ((m : ℝ) + 1) * ‖∑ y : X, starRingEnd ℂ (v y) • h (Fin.cons y x)‖
        ≤ Real.sqrt ((m : ℝ) + 1) * ((∑ y : X, ‖v y‖) * ‖h‖) :=
          mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      _ = C0 * ‖h‖ := by ring
  have hsq : ‖rawAnnihilateLinear X Val m v h‖ ^ 2 ≤
      ((Fintype.card (Fin m → X) : ℝ) * C0 * ‖h‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ x : Fin m → X, ‖(rawAnnihilateLinear X Val m v h) x‖ ^ 2
        ≤ ∑ _x : Fin m → X, (C0 * ‖h‖) ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2
      _ = (Fintype.card (Fin m → X) : ℝ) * (C0 * ‖h‖) ^ 2 := by simp
      _ ≤ ((Fintype.card (Fin m → X) : ℝ) * C0 * ‖h‖) ^ 2 := by
          by_cases hc : Fintype.card (Fin m → X) = 0
          · simp [hc]
          · have hc1 : (1 : ℝ) ≤ (Fintype.card (Fin m → X) : ℝ) := by
              exact_mod_cast Nat.pos_of_ne_zero hc
            have hle : (Fintype.card (Fin m → X) : ℝ) ≤ (Fintype.card (Fin m → X) : ℝ) ^ 2 := by
              nlinarith
            calc (Fintype.card (Fin m → X) : ℝ) * (C0 * ‖h‖) ^ 2
                ≤ (Fintype.card (Fin m → X) : ℝ) ^ 2 * (C0 * ‖h‖) ^ 2 :=
                  mul_le_mul_of_nonneg_right hle (sq_nonneg _)
              _ = ((Fintype.card (Fin m → X) : ℝ) * C0 * ‖h‖) ^ 2 := by ring
  have hC0_nn : 0 ≤ C0 := mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hnn : 0 ≤ (Fintype.card (Fin m → X) : ℝ) * C0 * ‖h‖ := by positivity
  have hnorm : ‖rawAnnihilateLinear X Val m v h‖ ≤ (Fintype.card (Fin m → X) : ℝ) * C0 * ‖h‖ := by
    nlinarith [norm_nonneg (rawAnnihilateLinear X Val m v h)]
  calc ‖rawAnnihilateLinear X Val m v h‖
      ≤ (Fintype.card (Fin m → X) : ℝ) * C0 * ‖h‖ := hnorm
    _ = Real.sqrt ((m : ℝ) + 1) * (Fintype.card (Fin m → X) : ℝ) * (∑ y : X, ‖v y‖) * ‖h‖ := by
        dsimp [C0]; ring

def rawAnnihilate (m : ℕ) (v : OneParticle X) :
    ManyBody X Val (m + 1) →L[ℂ] ManyBody X Val m :=
  (rawAnnihilateLinear X Val m v).mkContinuous
    (Real.sqrt ((m : ℝ) + 1) * (Fintype.card (Fin m → X) : ℝ) * ∑ y : X, ‖v y‖)
    (rawAnnihilateLinear_bound X Val m v)

omit [DecidableEq X] [CompleteSpace Val] in
lemma rawAnnihilate_apply (m : ℕ) (v : OneParticle X) (h : ManyBody X Val (m + 1))
    (x : Fin m → X) :
    rawAnnihilate X Val m v h x =
      (Real.sqrt ((m : ℝ) + 1) : ℂ) • ∑ y : X, starRingEnd ℂ (v y) • h (Fin.cons y x) := rfl

lemma rawAnnihilate_mem_antisym (m : ℕ) (v : OneParticle X) (g : antisymSector X Val (m + 1)) :
    rawAnnihilate X Val m v g.1 ∈ antisymSector X Val m := by
  intro τ
  ext x
  change rawAnnihilate X Val m v g.1 (x ∘ τ) =
    ((Equiv.Perm.sign τ : ℤ) • rawAnnihilate X Val m v g.1) x
  rw [unit_zsmul_eq_smul]
  change (Real.sqrt ((m : ℝ) + 1) : ℂ) •
      ∑ y : X, starRingEnd ℂ (v y) • g.1 (Fin.cons y (x ∘ τ)) =
    ((Equiv.Perm.sign τ : ℤ) : ℂ) •
      ((Real.sqrt ((m : ℝ) + 1) : ℂ) • ∑ y : X, starRingEnd ℂ (v y) • g.1 (Fin.cons y x))
  rw [smul_comm (((Equiv.Perm.sign τ : ℤ) : ℂ)) (Real.sqrt ((m : ℝ) + 1) : ℂ)]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_comm (((Equiv.Perm.sign τ : ℤ) : ℂ)) (starRingEnd ℂ (v y))]
  congr 1
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (0, τ)
  have hcons : Fin.cons y (x ∘ τ) = Fin.cons y x ∘ σ :=
    (cons_comp_decomposeFin_zero y x τ).symm
  have hanti : g.1 (Fin.cons y x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • g.1 (Fin.cons y x) := by
    have h1 := congr_fun (congr_arg WithLp.ofLp (g.2 σ)) (Fin.cons y x)
    rwa [unit_zsmul_eq_smul] at h1
  have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
    simp [σ]
  rw [hcons, hanti, hsign]

/-- Raw coordinate-`0` tensor insertion `E_m → E_{m+1}` scaled by `√(m + 1)`. -/
def rawCreate (m : ℕ) (u : OneParticle X) :
    ManyBody X Val m →L[ℂ] ManyBody X Val (m + 1) :=
  (rawAnnihilate X Val m u).adjoint

omit [DecidableEq X] in
lemma inner_rawCreate_right (m : ℕ) (u : OneParticle X) (h : ManyBody X Val (m + 1))
    (f : ManyBody X Val m) :
    ⟪h, rawCreate X Val m u f⟫_ℂ =
      ∑ z : Fin (m + 1) → X,
        ⟪h z, (Real.sqrt ((m : ℝ) + 1) : ℂ) • (u (z 0) • f (Fin.tail z))⟫_ℂ := by
  unfold rawCreate
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, rawAnnihilate_apply, inner_smul_left, sum_inner,
    Complex.conj_ofReal, starRingEnd_self_apply]
  simp_rw [Finset.mul_sum, ← inner_smul_right]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type',
    ← Equiv.sum_comp (consEquiv X m)]
  refine Finset.sum_congr rfl fun ⟨y, x⟩ _ => ?_
  simp [consEquiv, smul_smul]

omit [DecidableEq X] in
lemma rawCreate_apply (m : ℕ) (u : OneParticle X) (f : ManyBody X Val m)
    (z : Fin (m + 1) → X) :
    rawCreate X Val m u f z = (Real.sqrt ((m : ℝ) + 1) : ℂ) • (u (z 0) • f (Fin.tail z)) := by
  let w : ManyBody X Val (m + 1) := WithLp.toLp 2 fun z' =>
    (Real.sqrt ((m : ℝ) + 1) : ℂ) • (u (z' 0) • f (Fin.tail z'))
  have heq : rawCreate X Val m u f = w := by
    refine ext_inner_left ℂ fun h => ?_
    rw [inner_rawCreate_right]
    rfl
  exact congr_fun (congr_arg WithLp.ofLp heq) z

/-- Sector annihilation `a_m(v) : A_{m+1} →L[ℂ] A_m`. -/
def annihilateStep (m : ℕ) (v : OneParticle X) :
    antisymSector X Val (m + 1) →L[ℂ] antisymSector X Val m :=
  ((rawAnnihilate X Val m v).comp (antisymSector X Val (m + 1)).subtypeL).codRestrict
    (antisymSector X Val m) (rawAnnihilate_mem_antisym X Val m v)

lemma annihilateStep_coe_apply (m : ℕ) (v : OneParticle X) (g : antisymSector X Val (m + 1)) :
    (annihilateStep X Val m v g : ManyBody X Val m) = rawAnnihilate X Val m v g.1 := rfl

lemma annihilateStep_add (m : ℕ) (v₁ v₂ : OneParticle X) :
    annihilateStep X Val m (v₁ + v₂) = annihilateStep X Val m v₁ + annihilateStep X Val m v₂ := by
  ext g x : 3
  change rawAnnihilate X Val m (v₁ + v₂) g.1 x =
    rawAnnihilate X Val m v₁ g.1 x + rawAnnihilate X Val m v₂ g.1 x
  simp [rawAnnihilate_apply, add_smul, Finset.sum_add_distrib, smul_add]

lemma annihilateStep_smul (m : ℕ) (c : ℂ) (v : OneParticle X) :
    annihilateStep X Val m (c • v) = starRingEnd ℂ c • annihilateStep X Val m v := by
  ext g x : 3
  change rawAnnihilate X Val m (c • v) g.1 x = starRingEnd ℂ c • rawAnnihilate X Val m v g.1 x
  simp [rawAnnihilate_apply, Finset.smul_sum, mul_smul, smul_comm (starRingEnd ℂ c)]

/-- Sector creation `a_m†(u) = (a_m(u))† : A_m →L[ℂ] A_{m+1}`. -/
def createStep (m : ℕ) (u : OneParticle X) :
    antisymSector X Val m →L[ℂ] antisymSector X Val (m + 1) :=
  (annihilateStep X Val m u).adjoint

lemma createStep_eq_antisymProj_rawCreate (m : ℕ) (u : OneParticle X)
    (f : antisymSector X Val m) :
    createStep X Val m u f = antisymProj X Val (m + 1) (rawCreate X Val m u f.1) := by
  refine ext_inner_right ℂ fun g => ?_
  unfold createStep
  rw [ContinuousLinearMap.adjoint_inner_left, inner_antisymProj_left]
  change ⟪f.1, rawAnnihilate X Val m u g.1⟫_ℂ = ⟪rawCreate X Val m u f.1, g.1⟫_ℂ
  unfold rawCreate
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- Restricted one-body operator `S_m(A)` on `antisymSector X Val m`. -/
def oneBodySector (m : ℕ) (A : OneParticle X →L[ℂ] OneParticle X) :
    antisymSector X Val m →L[ℂ] antisymSector X Val m :=
  (((finiteCoordTensor X Val m).oneBody A).comp (antisymSector X Val m).subtypeL).codRestrict
    (antisymSector X Val m) fun g =>
      (finitePermTensor X Val m).oneBody_mem_antisymSubspace A g.2

lemma oneBodySector_coe_apply (m : ℕ) (A : OneParticle X →L[ℂ] OneParticle X)
    (g : antisymSector X Val m) :
    (oneBodySector X Val m A g : ManyBody X Val m) =
      (finiteCoordTensor X Val m).oneBody A g.1 := rfl

lemma oneBodySector_zero (A : OneParticle X →L[ℂ] OneParticle X)
    (g : antisymSector X Val 0) :
    oneBodySector X Val 0 A g = 0 := by
  ext x : 2
  change (finiteCoordTensor X Val 0).oneBody A g.1 x = 0
  simp [OneCoordTensor.oneBody]

lemma inner_coord_eq_of_antisym {m : ℕ} (g₁ g₂ : antisymSector X Val m) (r s : Fin m)
    (A : OneParticle X →L[ℂ] OneParticle X) :
    ⟪g₁.1, (finiteCoordTensor X Val m).coord r A g₂.1⟫_ℂ =
      ⟪g₁.1, (finiteCoordTensor X Val m).coord s A g₂.1⟫_ℂ := by
  let P := finitePermTensor X Val m
  let σ : Equiv.Perm (Fin m) := Equiv.swap r s
  have h1 : ⟪g₁.1, (finiteCoordTensor X Val m).coord r A g₂.1⟫_ℂ =
      ⟪P.perm σ g₁.1, P.perm σ ((finiteCoordTensor X Val m).coord r A g₂.1)⟫_ℂ :=
    ((P.perm σ).inner_map_map g₁.1 ((finiteCoordTensor X Val m).coord r A g₂.1)).symm
  rw [h1, P.perm_coord σ r A g₂.1, Equiv.swap_apply_left r s, g₁.2 σ, g₂.2 σ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- Sector identity `a_k†(u) a_k(v) = S_{k+1}(|u⟩⟨v|)` on `antisymSector X Val (k + 1)`. -/
lemma createStep_annihilateStep (k : ℕ) (u v : OneParticle X)
    (g : antisymSector X Val (k + 1)) :
    createStep X Val k u (annihilateStep X Val k v g) =
      oneBodySector X Val (k + 1) (InnerProductSpace.rankOne ℂ u v) g := by
  refine ext_inner_left ℂ fun g₁ => ?_
  unfold createStep
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hone : ⟪g₁, oneBodySector X Val (k + 1) (InnerProductSpace.rankOne ℂ u v) g⟫_ℂ =
      (((k : ℝ) + 1 : ℝ) : ℂ) *
        ⟪g₁.1, (finiteCoordTensor X Val (k + 1)).coord 0
          (InnerProductSpace.rankOne ℂ u v) g.1⟫_ℂ := by
    change ⟪g₁.1, (finiteCoordTensor X Val (k + 1)).oneBody
      (InnerProductSpace.rankOne ℂ u v) g.1⟫_ℂ = _
    have ha : (finiteCoordTensor X Val (k + 1)).oneBody (InnerProductSpace.rankOne ℂ u v) g.1 =
        ∑ r : Fin (k + 1),
          (finiteCoordTensor X Val (k + 1)).coord r (InnerProductSpace.rankOne ℂ u v) g.1 := by
      simp [OneCoordTensor.oneBody]
    rw [ha, inner_sum]
    calc ∑ r : Fin (k + 1),
            ⟪g₁.1, (finiteCoordTensor X Val (k + 1)).coord r
              (InnerProductSpace.rankOne ℂ u v) g.1⟫_ℂ
        = ∑ _r : Fin (k + 1),
            ⟪g₁.1, (finiteCoordTensor X Val (k + 1)).coord 0
              (InnerProductSpace.rankOne ℂ u v) g.1⟫_ℂ :=
          Finset.sum_congr rfl fun r _ =>
            inner_coord_eq_of_antisym X Val g₁ g r 0 (InnerProductSpace.rankOne ℂ u v)
      _ = (((k : ℝ) + 1 : ℝ) : ℂ) *
            ⟪g₁.1, (finiteCoordTensor X Val (k + 1)).coord 0
              (InnerProductSpace.rankOne ℂ u v) g.1⟫_ℂ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rfl
  rw [hone]
  change ⟪rawAnnihilate X Val k u g₁.1, rawAnnihilate X Val k v g.1⟫_ℂ = _
  have hsq : starRingEnd ℂ (Real.sqrt ((k : ℝ) + 1) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) =
      (((k : ℝ) + 1 : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  have hfactor : ∀ x : Fin k → X,
      ⟪rawAnnihilate X Val k u g₁.1 x, rawAnnihilate X Val k v g.1 x⟫_ℂ =
        (((k : ℝ) + 1 : ℝ) : ℂ) *
          ⟪∑ y₁ : X, starRingEnd ℂ (u y₁) • g₁.1 (Fin.cons y₁ x),
            ∑ y₂ : X, starRingEnd ℂ (v y₂) • g.1 (Fin.cons y₂ x)⟫_ℂ := by
    intro x
    rw [rawAnnihilate_apply, rawAnnihilate_apply, inner_smul_left, inner_smul_right,
      ← mul_assoc, hsq]
  rw [PiLp.inner_apply]
  simp_rw [hfactor, ← Finset.mul_sum]
  congr 1
  simp only [sum_inner, inner_smul_left, starRingEnd_self_apply]
  simp_rw [← inner_smul_right]
  have hrhs :
      ⟪g₁.1, (finiteCoordTensor X Val (k + 1)).coord 0
        (InnerProductSpace.rankOne ℂ u v) g.1⟫_ℂ =
        ∑ y₁ : X, ∑ x : Fin k → X,
          ⟪g₁.1 (Fin.cons y₁ x),
            coordCLM X Val 0 (InnerProductSpace.rankOne ℂ u v) g.1 (Fin.cons y₁ x)⟫_ℂ := by
    rw [PiLp.inner_apply, ← Equiv.sum_comp (consEquiv X k), Fintype.sum_prod_type]
    rfl
  rw [Finset.sum_comm, hrhs]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [coordCLM_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Fin.cons_zero, matElem_rankOne, update_cons_zero y₁ y₂ x, mul_smul]

/-- Sector identity `a_m(v) a_m†(u) = ⟪v, u⟫ • 1 - S_m(|u⟩⟨v|)` on `antisymSector X Val m`. -/
lemma annihilateStep_createStep (m : ℕ) (u v : OneParticle X) (f₂ : antisymSector X Val m) :
    annihilateStep X Val m v (createStep X Val m u f₂) =
      ⟪v, u⟫_ℂ • f₂ - oneBodySector X Val m (InnerProductSpace.rankOne ℂ u v) f₂ := by
  refine ext_inner_left ℂ fun f₁ => ?_
  have hlhs : ⟪f₁, annihilateStep X Val m v (createStep X Val m u f₂)⟫_ℂ =
      ⟪rawCreate X Val m v f₁.1, (antisymProj X Val (m + 1) (rawCreate X Val m u f₂.1) :
        ManyBody X Val (m + 1))⟫_ℂ := by
    have hadj : (annihilateStep X Val m v).adjoint = createStep X Val m v := rfl
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
    nth_rw 1 [createStep_eq_antisymProj_rawCreate X Val m v f₁]
    rw [inner_antisymProj_left, createStep_eq_antisymProj_rawCreate X Val m u f₂]
  rw [hlhs, antisymProj_coe_apply, inner_smul_right, inner_sum]
  have hdecomp := Equiv.sum_comp Equiv.Perm.decomposeFin.symm
    (fun σ : Equiv.Perm (Fin (m + 1)) =>
      ⟪rawCreate X Val m v f₁.1,
        (Equiv.Perm.sign σ : ℤ) • permManyBody X Val σ (rawCreate X Val m u f₂.1)⟫_ℂ)
  rw [← hdecomp, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have hsq : starRingEnd ℂ (Real.sqrt ((m : ℝ) + 1) : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) =
      (((m : ℝ) + 1 : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  have hp0 : ∑ τ : Equiv.Perm (Fin m),
      ⟪rawCreate X Val m v f₁.1,
        (Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, τ)) : ℤ) •
          permManyBody X Val (Equiv.Perm.decomposeFin.symm (0, τ))
            (rawCreate X Val m u f₂.1)⟫_ℂ =
      (Nat.factorial m : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ) * (⟪v, u⟫_ℂ * ⟪f₁, f₂⟫_ℂ) := by
    have hτ : ∀ τ : Equiv.Perm (Fin m),
        ⟪rawCreate X Val m v f₁.1,
          (Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, τ)) : ℤ) •
            permManyBody X Val (Equiv.Perm.decomposeFin.symm (0, τ))
              (rawCreate X Val m u f₂.1)⟫_ℂ =
        (((m : ℝ) + 1 : ℝ) : ℂ) * (⟪v, u⟫_ℂ * ⟪f₁, f₂⟫_ℂ) := by
      intro τ
      have hsign0 : Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, τ)) = Equiv.Perm.sign τ := by
        simp
      rw [hsign0]
      simp only [PiLp.inner_apply]
      have hterm : ∀ z : Fin (m + 1) → X,
          ⟪rawCreate X Val m v f₁.1 z,
            ((Equiv.Perm.sign τ : ℤ) •
              permManyBody X Val (Equiv.Perm.decomposeFin.symm (0, τ))
                (rawCreate X Val m u f₂.1)) z⟫_ℂ =
          (((m : ℝ) + 1 : ℝ) : ℂ) *
            ((starRingEnd ℂ (v (z 0)) * u (z 0)) * ⟪f₁.1 (Fin.tail z), f₂.1 (Fin.tail z)⟫_ℂ) := by
        intro z
        change ⟪rawCreate X Val m v f₁.1 z,
          (Equiv.Perm.sign τ : ℤ) •
            rawCreate X Val m u f₂.1 (z ∘ Equiv.Perm.decomposeFin.symm (0, τ))⟫_ℂ = _
        rw [rawCreate_apply, rawCreate_apply, Function.comp_apply,
          Equiv.Perm.decomposeFin_symm_apply_zero, tail_comp_decomposeFin_zero]
        have hf₂ : f₂.1 (Fin.tail z ∘ τ) = (Equiv.Perm.sign τ : ℤ) • f₂.1 (Fin.tail z) :=
          congr_fun (congr_arg WithLp.ofLp (f₂.2 τ)) (Fin.tail z)
        rw [hf₂]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
        · simp only [hs, Units.val_one, one_smul, inner_smul_left, inner_smul_right]
          rw [← hsq]
          ring
        · simp only [hs, Units.val_neg, Units.val_one, neg_smul, one_smul, smul_neg, neg_neg,
            inner_smul_left, inner_smul_right]
          rw [← hsq]
          ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp (consEquiv X m)]
      simp only [consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons,
        Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [RCLike.inner_apply, mul_comm]
    simp_rw [hτ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  have hpsucc : ∀ r : Fin m,
      ∑ τ : Equiv.Perm (Fin m),
        ⟪rawCreate X Val m v f₁.1,
          (Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (r.succ, τ)) : ℤ) •
            permManyBody X Val (Equiv.Perm.decomposeFin.symm (r.succ, τ))
              (rawCreate X Val m u f₂.1)⟫_ℂ =
      -(Nat.factorial m : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ) *
        ⟪f₁.1, (finiteCoordTensor X Val m).coord r
          (InnerProductSpace.rankOne ℂ u v) f₂.1⟫_ℂ := by
    intro r
    have hτ : ∀ τ : Equiv.Perm (Fin m),
        ⟪rawCreate X Val m v f₁.1,
          (Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (r.succ, τ)) : ℤ) •
            permManyBody X Val (Equiv.Perm.decomposeFin.symm (r.succ, τ))
              (rawCreate X Val m u f₂.1)⟫_ℂ =
        -(((m : ℝ) + 1 : ℝ) : ℂ) *
          ⟪f₁.1, (finiteCoordTensor X Val m).coord r
            (InnerProductSpace.rankOne ℂ u v) f₂.1⟫_ℂ := by
      intro τ
      have hsignr : Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (r.succ, τ)) =
          -Equiv.Perm.sign τ := by
        simp [Fin.succ_ne_zero r]
      rw [hsignr]
      simp only [PiLp.inner_apply]
      have hterm : ∀ z : Fin (m + 1) → X,
          ⟪rawCreate X Val m v f₁.1 z,
            (((-Equiv.Perm.sign τ : ℤˣ) : ℤ) •
              permManyBody X Val (Equiv.Perm.decomposeFin.symm (r.succ, τ))
                (rawCreate X Val m u f₂.1)) z⟫_ℂ =
          -(((m : ℝ) + 1 : ℝ) : ℂ) *
            ⟪f₁.1 (Fin.tail z),
              (u (z r.succ) * starRingEnd ℂ (v (z 0))) •
                f₂.1 (Function.update (Fin.tail z) r (z 0))⟫_ℂ := by
        intro z
        change ⟪rawCreate X Val m v f₁.1 z,
          ((-Equiv.Perm.sign τ : ℤˣ) : ℤ) •
            rawCreate X Val m u f₂.1 (z ∘ Equiv.Perm.decomposeFin.symm (r.succ, τ))⟫_ℂ = _
        rw [rawCreate_apply, rawCreate_apply, Function.comp_apply,
          Equiv.Perm.decomposeFin_symm_apply_zero, tail_comp_decomposeFin_succ]
        have hf₂ : f₂.1 (Function.update (Fin.tail z) r (z 0) ∘ τ) =
            (Equiv.Perm.sign τ : ℤ) • f₂.1 (Function.update (Fin.tail z) r (z 0)) :=
          congr_fun (congr_arg WithLp.ofLp (f₂.2 τ)) (Function.update (Fin.tail z) r (z 0))
        rw [hf₂]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
        · simp only [hs, Units.val_neg, Units.val_one, neg_smul, one_smul,
            inner_neg_right, inner_smul_left, inner_smul_right]
          rw [← hsq]
          ring
        · simp only [hs, neg_neg, Units.val_neg, Units.val_one, neg_smul, one_smul, smul_neg,
            inner_neg_right, inner_smul_left, inner_smul_right]
          rw [← hsq]
          ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp (consEquiv X m)]
      simp only [consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← inner_sum]
      congr 1
      simp_rw [← matElem_rankOne u v]
      rfl
    simp_rw [hτ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hp0]
  simp_rw [hpsucc, ← Finset.mul_sum]
  have hfac : ((Nat.factorial (m + 1) : ℂ)⁻¹) *
      ((Nat.factorial m : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ)) = 1 := by
    have h1 : (Nat.factorial (m + 1) : ℂ) =
        (Nat.factorial m : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hne : (Nat.factorial (m + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    rw [← h1, inv_mul_cancel₀ hne]
  have hone : ∑ r : Fin m,
      ⟪f₁.1, (finiteCoordTensor X Val m).coord r (InnerProductSpace.rankOne ℂ u v) f₂.1⟫_ℂ =
      ⟪f₁, oneBodySector X Val m (InnerProductSpace.rankOne ℂ u v) f₂⟫_ℂ := by
    change _ = ⟪f₁.1, (finiteCoordTensor X Val m).oneBody
      (InnerProductSpace.rankOne ℂ u v) f₂.1⟫_ℂ
    have ha : (finiteCoordTensor X Val m).oneBody (InnerProductSpace.rankOne ℂ u v) f₂.1 =
        ∑ r : Fin m,
          (finiteCoordTensor X Val m).coord r (InnerProductSpace.rankOne ℂ u v) f₂.1 := by
      simp [OneCoordTensor.oneBody]
    rw [ha, inner_sum]
  rw [hone, inner_sub_right, inner_smul_right]
  calc ((Nat.factorial (m + 1) : ℂ)⁻¹) *
        ((Nat.factorial m : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ) * (⟪v, u⟫_ℂ * ⟪f₁, f₂⟫_ℂ) +
          -(Nat.factorial m : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ) *
            ⟪f₁, oneBodySector X Val m (InnerProductSpace.rankOne ℂ u v) f₂⟫_ℂ)
      = (((Nat.factorial (m + 1) : ℂ)⁻¹) *
          ((Nat.factorial m : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ))) *
          (⟪v, u⟫_ℂ * ⟪f₁, f₂⟫_ℂ -
            ⟪f₁, oneBodySector X Val m (InnerProductSpace.rankOne ℂ u v) f₂⟫_ℂ) := by ring
    _ = ⟪v, u⟫_ℂ * ⟪f₁, f₂⟫_ℂ -
          ⟪f₁, oneBodySector X Val m (InnerProductSpace.rankOne ℂ u v) f₂⟫_ℂ := by
        rw [hfac, one_mul]

/-! ### Concrete Fock space `FockVal X Val` and `CARRep` -/

/-- Fermionic Fock space over `OneParticle X` tensored with `Val`, realized as the finite
`L²` direct sum of `antisymSector X Val m` for `0 ≤ m ≤ Fintype.card X`. -/
abbrev FockVal : Type _ :=
  PiLp 2 (fun m : Fin (Fintype.card X + 1) => antisymSector X Val m.1)

/-- Isometric inclusion of the `m`-th sector into `FockVal X Val`. -/
def singleFockSector (m : Fin (Fintype.card X + 1)) :
    antisymSector X Val m.1 →ₗᵢ[ℂ] FockVal X Val where
  toFun g := WithLp.toLp 2 fun m' => if h : m' = m then h ▸ g else 0
  map_add' g₁ g₂ := by
    ext m' : 2
    by_cases h : m' = m
    · subst h; simp
    · simp [h]
  map_smul' c g := by
    ext m' : 2
    by_cases h : m' = m
    · subst h; simp
    · simp [h]
  norm_map' g := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro hm
      exact absurd (Finset.mem_univ m) hm

@[simp]
lemma singleFockSector_apply_self (m : Fin (Fintype.card X + 1))
    (g : antisymSector X Val m.1) :
    singleFockSector X Val m g m = g := by
  change (if h : m = m then h ▸ g else 0) = g
  simp

lemma singleFockSector_apply_of_ne (m m' : Fin (Fintype.card X + 1))
    (g : antisymSector X Val m.1) (hne : m' ≠ m) :
    singleFockSector X Val m g m' = 0 := by
  change (if h : m' = m then h ▸ g else 0) = 0
  simp [hne]

/-- Underlying linear map for Fock annihilation on `FockVal X Val`. -/
def fockAnnihilateLinear (v : OneParticle X) :
    FockVal X Val →ₗ[ℂ] FockVal X Val where
  toFun Ψ := WithLp.toLp 2 fun m =>
    if h : m.1 < Fintype.card X then
      annihilateStep X Val m.1 v (Ψ ⟨m.1 + 1, Nat.add_lt_add_right h 1⟩)
    else 0
  map_add' Ψ₁ Ψ₂ := by
    ext m : 2
    by_cases h : m.1 < Fintype.card X <;> simp [h]
  map_smul' c Ψ := by
    ext m : 2
    by_cases h : m.1 < Fintype.card X <;> simp [h]

lemma fockAnnihilateLinear_bound (v : OneParticle X) (Ψ : FockVal X Val) :
    ‖fockAnnihilateLinear X Val v Ψ‖ ≤
      (∑ m : Fin (Fintype.card X + 1), ‖annihilateStep X Val m.1 v‖) * ‖Ψ‖ := by
  set B : ℝ := ∑ m : Fin (Fintype.card X + 1), ‖annihilateStep X Val m.1 v‖
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun m _ => norm_nonneg (annihilateStep X Val m.1 v)
  have hpt : ∀ m : Fin (Fintype.card X + 1),
      ‖(fockAnnihilateLinear X Val v Ψ) m‖ ≤ ‖annihilateStep X Val m.1 v‖ * ‖Ψ‖ := by
    intro m
    change ‖(if h : m.1 < Fintype.card X then
      annihilateStep X Val m.1 v (Ψ ⟨m.1 + 1, Nat.add_lt_add_right h 1⟩) else 0)‖ ≤ _
    split_ifs with h
    · refine (ContinuousLinearMap.le_opNorm (annihilateStep X Val m.1 v) _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (annihilateStep X Val m.1 v))
      have hsq : ‖Ψ ⟨m.1 + 1, Nat.add_lt_add_right h 1⟩‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (fun k _ => sq_nonneg ‖Ψ k‖) (Finset.mem_univ _)
      nlinarith [norm_nonneg (Ψ ⟨m.1 + 1, Nat.add_lt_add_right h 1⟩), norm_nonneg Ψ]
    · rw [norm_zero]
      exact mul_nonneg (norm_nonneg (annihilateStep X Val m.1 v)) (norm_nonneg Ψ)
  have hsq : ‖fockAnnihilateLinear X Val v Ψ‖ ^ 2 ≤ (B * ‖Ψ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ m : Fin (Fintype.card X + 1), ‖(fockAnnihilateLinear X Val v Ψ) m‖ ^ 2
        ≤ ∑ m : Fin (Fintype.card X + 1),
            (‖annihilateStep X Val m.1 v‖ * ‖Ψ‖) ^ 2 :=
          Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hpt m) 2
      _ ≤ (∑ m : Fin (Fintype.card X + 1),
            ‖annihilateStep X Val m.1 v‖ * ‖Ψ‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun m _ =>
            mul_nonneg (norm_nonneg (annihilateStep X Val m.1 v)) (norm_nonneg Ψ)
      _ = (B * ‖Ψ‖) ^ 2 := by rw [Finset.sum_mul]
  have hnn : 0 ≤ B * ‖Ψ‖ := mul_nonneg hB_nn (norm_nonneg Ψ)
  nlinarith [norm_nonneg (fockAnnihilateLinear X Val v Ψ)]

/-- Fock annihilation operator `a(v)` on `FockVal X Val`. -/
def fockAnnihilate (v : OneParticle X) : FockVal X Val →L[ℂ] FockVal X Val :=
  (fockAnnihilateLinear X Val v).mkContinuous
    (∑ m : Fin (Fintype.card X + 1), ‖annihilateStep X Val m.1 v‖)
    (fockAnnihilateLinear_bound X Val v)

lemma fockAnnihilate_apply (v : OneParticle X) (Ψ : FockVal X Val)
    (m : Fin (Fintype.card X + 1)) :
    fockAnnihilate X Val v Ψ m =
      if h : m.1 < Fintype.card X then
        annihilateStep X Val m.1 v (Ψ ⟨m.1 + 1, Nat.add_lt_add_right h 1⟩)
      else 0 := rfl

lemma fockAnnihilate_add (v₁ v₂ : OneParticle X) :
    fockAnnihilate X Val (v₁ + v₂) = fockAnnihilate X Val v₁ + fockAnnihilate X Val v₂ := by
  ext Ψ m : 2
  rw [add_apply, PiLp.add_apply, fockAnnihilate_apply, fockAnnihilate_apply, fockAnnihilate_apply]
  split_ifs with h
  · rw [annihilateStep_add, add_apply]
  · simp

lemma fockAnnihilate_smul (c : ℂ) (v : OneParticle X) :
    fockAnnihilate X Val (c • v) = starRingEnd ℂ c • fockAnnihilate X Val v := by
  ext Ψ m : 2
  rw [smul_apply, PiLp.smul_apply, fockAnnihilate_apply, fockAnnihilate_apply]
  split_ifs with h
  · rw [annihilateStep_smul, smul_apply]
  · simp

lemma fockCreate_map_add (u₁ u₂ : OneParticle X) :
    (fockAnnihilate X Val (u₁ + u₂)).adjoint =
      (fockAnnihilate X Val u₁).adjoint + (fockAnnihilate X Val u₂).adjoint := by
  rw [fockAnnihilate_add, map_add]

lemma fockCreate_map_smul (c : ℂ) (u : OneParticle X) :
    (fockAnnihilate X Val (c • u)).adjoint = c • (fockAnnihilate X Val u).adjoint := by
  rw [fockAnnihilate_smul, LinearIsometryEquiv.map_smulₛₗ, starRingEnd_self_apply]

/-- Fock creation operator `a†(u) = (a(u))†` on `FockVal X Val`, bundled linearly in `u`. -/
def fockCreateLinear :
    OneParticle X →ₗ[ℂ] (FockVal X Val →L[ℂ] FockVal X Val) where
  toFun u := (fockAnnihilate X Val u).adjoint
  map_add' := fockCreate_map_add X Val
  map_smul' := fockCreate_map_smul X Val

lemma fockCreateLinear_apply_zero (u : OneParticle X) (Ψ : FockVal X Val)
    (hm : 0 < Fintype.card X + 1) :
    fockCreateLinear X Val u Ψ ⟨0, hm⟩ = 0 := by
  let z0 : Fin (Fintype.card X + 1) := ⟨0, hm⟩
  refine ext_inner_right ℂ fun g => ?_
  have h1 : ⟪fockCreateLinear X Val u Ψ z0, g⟫_ℂ =
      ⟪fockCreateLinear X Val u Ψ, singleFockSector X Val z0 g⟫_ℂ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single z0]
    · rw [singleFockSector_apply_self]
    · intro m _ hne
      rw [singleFockSector_apply_of_ne X Val z0 m g hne, inner_zero_right]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1]
  change ⟪(fockAnnihilate X Val u).adjoint Ψ, singleFockSector X Val z0 g⟫_ℂ = ⟪0, g⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  have hz : fockAnnihilate X Val u (singleFockSector X Val z0 g) = 0 := by
    ext m : 2
    rw [fockAnnihilate_apply]
    split_ifs with h
    · have hne : (⟨m.1 + 1, Nat.add_lt_add_right h 1⟩ : Fin (Fintype.card X + 1)) ≠ z0 := by
        intro heq
        exact Nat.succ_ne_zero m.1 (congr_arg Fin.val heq)
      rw [singleFockSector_apply_of_ne X Val z0 _ g hne, map_zero]
      rfl
    · rfl
  rw [hz, inner_zero_right]

lemma fockCreateLinear_apply_succ (u : OneParticle X) (Ψ : FockVal X Val) {k : ℕ}
    (hk : k < Fintype.card X) :
    fockCreateLinear X Val u Ψ ⟨k + 1, Nat.add_lt_add_right hk 1⟩ =
      createStep X Val k u (Ψ ⟨k, Nat.lt_succ_of_lt hk⟩) := by
  let k1 : Fin (Fintype.card X + 1) := ⟨k + 1, Nat.add_lt_add_right hk 1⟩
  let k0 : Fin (Fintype.card X + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  refine ext_inner_right ℂ fun g => ?_
  have h1 : ⟪fockCreateLinear X Val u Ψ k1, g⟫_ℂ =
      ⟪fockCreateLinear X Val u Ψ, singleFockSector X Val k1 g⟫_ℂ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k1]
    · rw [singleFockSector_apply_self]
    · intro m _ hm
      rw [singleFockSector_apply_of_ne X Val k1 m g hm, inner_zero_right]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1]
  change ⟪(fockAnnihilate X Val u).adjoint Ψ, singleFockSector X Val k1 g⟫_ℂ =
    ⟪(annihilateStep X Val k u).adjoint (Ψ k0), g⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    PiLp.inner_apply, Finset.sum_eq_single k0]
  · rw [fockAnnihilate_apply]
    have hk0 : k0.1 < Fintype.card X := hk
    simp only [hk0, dite_true]
    change ⟪Ψ k0, annihilateStep X Val k u (singleFockSector X Val k1 g k1)⟫_ℂ =
      ⟪Ψ k0, annihilateStep X Val k u g⟫_ℂ
    rw [singleFockSector_apply_self]
  · intro m _ hm
    rw [fockAnnihilate_apply]
    split_ifs with h
    · have hne : (⟨m.1 + 1, Nat.add_lt_add_right h 1⟩ : Fin (Fintype.card X + 1)) ≠ k1 := by
        intro heq
        apply hm
        ext
        exact Nat.succ.inj (congr_arg Fin.val heq)
      rw [singleFockSector_apply_of_ne X Val k1 _ g hne, map_zero, inner_zero_right]
    · exact inner_zero_right _
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma fockCreateLinear_anticomm (v u : OneParticle X) :
    star (fockCreateLinear X Val v) * fockCreateLinear X Val u +
      fockCreateLinear X Val u * star (fockCreateLinear X Val v) =
      ⟪v, u⟫_ℂ • (1 : FockVal X Val →L[ℂ] FockVal X Val) := by
  have hstar : star (fockCreateLinear X Val v) = fockAnnihilate X Val v :=
    ContinuousLinearMap.adjoint_adjoint (fockAnnihilate X Val v)
  rw [hstar]
  ext Ψ m : 2
  rw [add_apply, smul_apply, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply]
  change fockAnnihilate X Val v (fockCreateLinear X Val u Ψ) m +
      fockCreateLinear X Val u (fockAnnihilate X Val v Ψ) m = ⟪v, u⟫_ℂ • Ψ m
  have hfirst : fockAnnihilate X Val v (fockCreateLinear X Val u Ψ) m =
      ⟪v, u⟫_ℂ • Ψ m - oneBodySector X Val m.1 (InnerProductSpace.rankOne ℂ u v) (Ψ m) := by
    rw [fockAnnihilate_apply]
    split_ifs with h
    · rw [fockCreateLinear_apply_succ X Val u Ψ h]
      exact annihilateStep_createStep X Val m.1 u v (Ψ m)
    · have hzero : createStep X Val m.1 u (Ψ m) = 0 :=
        antisymSector_eq_zero_of_card_lt X Val (by omega) _
      have hid := annihilateStep_createStep X Val m.1 u v (Ψ m)
      rw [hzero, map_zero] at hid
      exact hid
  have hsecond : fockCreateLinear X Val u (fockAnnihilate X Val v Ψ) m =
      oneBodySector X Val m.1 (InnerProductSpace.rankOne ℂ u v) (Ψ m) := by
    rcases m with ⟨mval, hm⟩
    cases mval with
    | zero =>
      rw [fockCreateLinear_apply_zero X Val u (fockAnnihilate X Val v Ψ) hm,
        oneBodySector_zero]
    | succ k =>
      have hk : k < Fintype.card X := Nat.lt_of_succ_lt_succ hm
      rw [fockCreateLinear_apply_succ X Val u (fockAnnihilate X Val v Ψ) hk,
        fockAnnihilate_apply]
      simp only [hk, dite_true]
      exact createStep_annihilateStep X Val k u v (Ψ ⟨k + 1, hm⟩)
  rw [hfirst, hsecond, sub_add_cancel]

/-- Concrete Hilbert-space CAR representation on `FockVal X Val`. -/
def finiteCARRep : CARRep (OneParticle X) (FockVal X Val) where
  create := fockCreateLinear X Val
  anticomm_star_create := fockCreateLinear_anticomm X Val

lemma zeroFockEmbed_norm {j : ℕ} (hj : ¬j < Fintype.card X + 1) (g : antisymSector X Val j) :
    ‖(0 : FockVal X Val)‖ = ‖g‖ := by
  have hg : g = 0 := antisymSector_eq_zero_of_card_lt X Val (by omega) g
  simp [hg]

/-- Isometric embedding of the `j`-particle antisymmetric sector into `FockVal X Val` for any `j : ℕ`. -/
def finiteSectorEmbed (j : ℕ) :
    antisymSector X Val j →ₗᵢ[ℂ] FockVal X Val :=
  if hj : j < Fintype.card X + 1 then
    singleFockSector X Val ⟨j, hj⟩
  else
    { toFun := fun _ => 0
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      norm_map' := zeroFockEmbed_norm X Val hj }

lemma finiteSectorEmbed_oneBody_rankOne (j : ℕ) (u v : OneParticle X)
    (g : antisymSector X Val j) :
    finiteSectorEmbed X Val j
        ⟨(finiteCoordTensor X Val j).oneBody (InnerProductSpace.rankOne ℂ u v) g.1,
          (finitePermTensor X Val j).oneBody_mem_antisymSubspace _ g.2⟩ =
      (finiteCARRep X Val).create u
        ((finiteCARRep X Val).annihilate v (finiteSectorEmbed X Val j g)) := by
  unfold finiteSectorEmbed
  split_ifs with hj
  · have hann : (finiteCARRep X Val).annihilate v = fockAnnihilate X Val v :=
      ContinuousLinearMap.adjoint_adjoint (fockAnnihilate X Val v)
    rw [hann]
    have hcre : (finiteCARRep X Val).create = fockCreateLinear X Val := rfl
    rw [hcre]
    ext m : 1
    suffices hsec : (singleFockSector X Val ⟨j, hj⟩
        (oneBodySector X Val j (InnerProductSpace.rankOne ℂ u v) g)) m =
        fockCreateLinear X Val u (fockAnnihilate X Val v (singleFockSector X Val ⟨j, hj⟩ g)) m by
      exact hsec
    rcases m with ⟨mval, hm⟩
    cases mval with
    | zero =>
      rw [fockCreateLinear_apply_zero X Val u _ hm]
      by_cases hj0 : j = 0
      · subst hj0
        exact (singleFockSector_apply_self X Val ⟨0, hm⟩ _).trans
          (oneBodySector_zero X Val _ g)
      · have hne : (⟨0, hm⟩ : Fin (Fintype.card X + 1)) ≠ ⟨j, hj⟩ := by
          intro heq
          exact hj0 (congr_arg Fin.val heq).symm
        exact singleFockSector_apply_of_ne X Val ⟨j, hj⟩ ⟨0, hm⟩ _ hne
    | succ k =>
      have hk : k < Fintype.card X := Nat.lt_of_succ_lt_succ hm
      rw [fockCreateLinear_apply_succ X Val u _ hk, fockAnnihilate_apply]
      simp only [hk, dite_true]
      by_cases hkj : k + 1 = j
      · subst hkj
        change singleFockSector X Val ⟨k + 1, hm⟩
            (oneBodySector X Val (k + 1) (InnerProductSpace.rankOne ℂ u v) g) ⟨k + 1, hm⟩ =
          createStep X Val k u
            (annihilateStep X Val k v (singleFockSector X Val ⟨k + 1, hm⟩ g ⟨k + 1, hm⟩))
        rw [singleFockSector_apply_self, singleFockSector_apply_self, createStep_annihilateStep]
      · have hne : (⟨k + 1, hm⟩ : Fin (Fintype.card X + 1)) ≠ ⟨j, hj⟩ := by
          intro heq
          exact hkj (congr_arg Fin.val heq)
        have h0 : singleFockSector X Val ⟨j, hj⟩ g ⟨k + 1, hm⟩ = 0 :=
          singleFockSector_apply_of_ne X Val ⟨j, hj⟩ ⟨k + 1, hm⟩ g hne
        change singleFockSector X Val ⟨j, hj⟩
            (oneBodySector X Val j (InnerProductSpace.rankOne ℂ u v) g) ⟨k + 1, hm⟩ =
          createStep X Val k u
            (annihilateStep X Val k v (singleFockSector X Val ⟨j, hj⟩ g ⟨k + 1, hm⟩))
        rw [h0, map_zero, map_zero]
        exact singleFockSector_apply_of_ne X Val ⟨j, hj⟩ ⟨k + 1, hm⟩ _ hne
  · simp only [LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_zero]

/-- Concrete `AntisymCARRep` connecting `finiteCoordTensor` and `finiteCARRep` for all `j : ℕ`. -/
def finiteAntisymCARRep (j : ℕ) :
    AntisymCARRep (finiteCoordTensor X Val j) (finiteCARRep X Val) :=
  (finitePermTensor X Val j).toAntisymCARRep (finiteCARRep X Val)
    (finiteSectorEmbed X Val j) (finiteSectorEmbed_oneBody_rankOne X Val j)

@[simp]
lemma finiteAntisymCARRep_sector (j : ℕ) :
    (finiteAntisymCARRep X Val j).sector = antisymSector X Val j := rfl

end ConcreteManyBody

/-! ### Concrete `PositionCalculus`, `PositionReadout`, and concrete Lemma 7.2 -/

section ConcretePosition

variable (X : Type*) [Fintype X] [DecidableEq X]

/-- Pointwise multiplication operator `(mul φ u) y = φ(y) u(y)` on `OneParticle X`. -/
def finiteMulLinear (φ : X → ℝ) : OneParticle X →ₗ[ℂ] OneParticle X where
  toFun u := WithLp.toLp 2 fun y => (φ y : ℂ) * u y
  map_add' u₁ u₂ := by ext y; simp [mul_add]
  map_smul' c u := by ext y; simp [mul_left_comm]

omit [DecidableEq X] in
lemma finiteMulLinear_bound (φ : X → ℝ) (u : OneParticle X) :
    ‖finiteMulLinear X φ u‖ ≤ (∑ y : X, |φ y|) * ‖u‖ := by
  set M : ℝ := ∑ y : X, |φ y|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : ‖finiteMulLinear X φ u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ y : X, ‖(φ y : ℂ) * u y‖ ^ 2
        ≤ ∑ y : X, (|φ y| * ‖u‖) ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have huy : ‖u y‖ ≤ ‖u‖ := by
            have hu2 : ‖u y‖ ^ 2 ≤ ‖u‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]
              exact Finset.single_le_sum (fun z _ => sq_nonneg ‖u z‖) (Finset.mem_univ y)
            nlinarith [norm_nonneg (u y), norm_nonneg u]
          have hle : |φ y| * ‖u y‖ ≤ |φ y| * ‖u‖ :=
            mul_le_mul_of_nonneg_left huy (abs_nonneg _)
          exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hle 2
      _ ≤ (∑ y : X, |φ y| * ‖u‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun y _ =>
            mul_nonneg (abs_nonneg _) (norm_nonneg _)
      _ = (M * ‖u‖) ^ 2 := by rw [Finset.sum_mul]
  have hnn : 0 ≤ M * ‖u‖ := mul_nonneg hM_nn (norm_nonneg u)
  nlinarith [norm_nonneg (finiteMulLinear X φ u)]

/-- Bounded multiplication operator `(finiteMulOp X φ u) y = φ(y) u(y)` on `OneParticle X`. -/
def finiteMulOp (φ : X → ℝ) : OneParticle X →L[ℂ] OneParticle X :=
  (finiteMulLinear X φ).mkContinuous (∑ y : X, |φ y|) (finiteMulLinear_bound X φ)

omit [DecidableEq X] in
lemma finiteMulOp_apply (φ : X → ℝ) (u : OneParticle X) (y : X) :
    finiteMulOp X φ u y = (φ y : ℂ) * u y := rfl

lemma matElem_finiteMulOp (φ : X → ℝ) (x y : X) :
    matElem (finiteMulOp X φ) x y = if x = y then (φ x : ℂ) else 0 := by
  rw [matElem, inner_delta_left, finiteMulOp_apply, delta_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

omit [DecidableEq X] in
lemma finiteMulOp_one : finiteMulOp X (fun _ => 1) = 1 := by
  ext u y
  change ((1 : ℝ) : ℂ) * u y = u y
  simp

omit [DecidableEq X] in
lemma finiteMulOp_sub (φ ψ : X → ℝ) :
    finiteMulOp X (fun y => φ y - ψ y) = finiteMulOp X φ - finiteMulOp X ψ := by
  ext u y
  change ((φ y - ψ y : ℝ) : ℂ) * u y = (φ y : ℂ) * u y - (ψ y : ℂ) * u y
  push_cast
  ring

omit [DecidableEq X] in
lemma finiteMulOp_mul (φ ψ : X → ℝ) :
    finiteMulOp X (fun y => φ y * ψ y) = finiteMulOp X φ * finiteMulOp X ψ := by
  ext u y
  change ((φ y * ψ y : ℝ) : ℂ) * u y = (φ y : ℂ) * ((ψ y : ℂ) * u y)
  push_cast
  ring

omit [DecidableEq X] in
lemma finiteMulOp_isSelfAdjoint (φ : X → ℝ) :
    IsSelfAdjoint (finiteMulOp X φ) := by
  change (finiteMulOp X φ).adjoint = finiteMulOp X φ
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro u₁ u₂
  simp only [PiLp.inner_apply, finiteMulOp_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- Concrete `PositionCalculus` on `OneParticle X`. -/
def finitePositionCalculus [MeasurableSpace X] :
    PositionCalculus (OneParticle X) X where
  mulOp := finiteMulOp X
  mulOp_one := finiteMulOp_one X
  mulOp_sub {φ ψ} _ _ := finiteMulOp_sub X φ ψ
  mulOp_mul {φ ψ} _ _ := finiteMulOp_mul X φ ψ
  mulOp_isSelfAdjoint {φ} _ := finiteMulOp_isSelfAdjoint X φ

omit [DecidableEq X] in
lemma finiteNorm_sq_eq_lintegral [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (Val : Type*) [NormedAddCommGroup Val] (j : ℕ) (g : ManyBody X Val j) :
    ENNReal.ofReal (‖g‖ ^ 2) =
      ∫⁻ x : Fin j → X, ENNReal.ofReal (‖g x‖ ^ 2) ∂(Measure.count : Measure (Fin j → X)) := by
  rw [lintegral_count, tsum_fintype, PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]

lemma finiteVal_coord_mulOp [MeasurableSpace X] (Val : Type*) [NormedAddCommGroup Val]
    [InnerProductSpace ℂ Val] [CompleteSpace Val] (j : ℕ) (r : Fin j) {φ : X → ℝ}
    (_ : IsBddMeasurable φ) (g : ManyBody X Val j) :
    ∀ᵐ x ∂(Measure.count : Measure (Fin j → X)),
      ((finiteCoordTensor X Val j).coord r ((finitePositionCalculus X).mulOp φ) g) x =
        (φ (x r) : ℂ) • g x :=
  Filter.Eventually.of_forall fun x => by
    change coordCLM X Val r (finiteMulOp X φ) g x = (φ (x r) : ℂ) • g x
    rw [coordCLM_apply]
    simp_rw [matElem_finiteMulOp]
    rw [Finset.sum_eq_single (x r)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h
      exact absurd (Finset.mem_univ (x r)) h

/-- Concrete `PositionReadout` on `ManyBody X Val j` with counting measure on `Fin j → X`. -/
def finitePositionReadout [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (Val : Type*) [NormedAddCommGroup Val] [InnerProductSpace ℂ Val] [CompleteSpace Val]
    (j : ℕ) :
    PositionReadout (finiteCoordTensor X Val j) (finitePositionCalculus X)
      (Measure.count : Measure (Fin j → X)) Val where
  val g x := g x
  val_add _ _ := Filter.Eventually.of_forall fun _ => rfl
  val_smul _ _ := Filter.Eventually.of_forall fun _ => rfl
  norm_sq_eq_lintegral := finiteNorm_sq_eq_lintegral X Val j
  val_coord_mulOp r {_} hφ g := finiteVal_coord_mulOp X Val j r hφ g

end ConcretePosition

/-- **Concrete Zero-Hypothesis Lemma 7.2 for finite configuration spaces**:
for any finite space `X`, value Hilbert space `Val`, normalized antisymmetric function
`f : ManyBody X Val j` (`j ≥ 1`), rank-`j` projection `P` on `OneParticle X = ℓ²(X; ℂ)`,
function `0 ≤ χ ≤ 1` on `X`, `η > 0`, and integer `k ≥ 1`, the joint position law
`Measure.count.withDensity (fun x => ENNReal.ofReal (‖f x‖²))` satisfies the exact inequality of
Lemma 7.2 (`round_drop.tex`, lines 599–612). -/
theorem concrete_finite_lemma_7_2 {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {Val : Type*} [NormedAddCommGroup Val] [InnerProductSpace ℂ Val] [CompleteSpace Val]
    {j : ℕ} (hj : 1 ≤ j)
    {f : ManyBody X Val j} (hf : f ∈ antisymSector X Val j) (hf1 : ‖f‖ = 1)
    {P : OneParticle X →L[ℂ] OneParticle X} (hP : IsRankProj j P)
    {χ : X → ℝ} (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    let Γ := (finiteAntisymCARRep X Val j).oneRDM f hf
    Real.sqrt (((finitePositionReadout X Val j).jointLaw f).real
        {x : Fin j → X |
          η * (j : ℝ) ≤
            |(∑ i : Fin j, χ (x i)) - projTraceRe P (finiteMulOp X χ)|}) ≤
      Real.sqrt (nOut j P Γ / (k : ℝ)) +
        (2 * (k : ℝ) + 2 * Real.sqrt ((j : ℝ) * ((k : ℝ) + 1))) / (η * (j : ℝ)) :=
  lemma_7_2 (finiteAntisymCARRep X Val j) (finitePositionReadout X Val j)
    hj hf hf1 hP Measurable.of_discrete hχ0 hχ1 hη hk

end RoundDrop.Number
