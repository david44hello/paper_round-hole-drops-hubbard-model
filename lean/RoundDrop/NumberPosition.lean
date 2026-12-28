-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.NumberTensorCAR

/-!
# Position measurement and Lemma 7.2 (`lem:fluct`)

Basic equational structural models for:
1. `PositionCalculus H X`: multiplication operators `mulOp χ : H →L[ℂ] H` for bounded measurable
   functions `χ : X → ℝ`, from which `IsPosContraction (mulOp χ)` for `0 ≤ χ ≤ 1` is derived.
2. `PositionReadout C pos μj Val`: `j`-variable Hilbert-space-valued wave-function evaluation
   `val : Ej → (Fin j → X) → Val` satisfying `‖g‖² = ∫ ‖val g (x)‖² dμj(x)` and coordinate
   multiplication `(coord r (mulOp φ) g)(x) = φ(x_r) g(x)`.
3. The joint position law `jointLaw f` with density `‖val f (x)‖²`, proved to be a probability
   measure when `‖f‖ = 1`, together with the second-moment deviation inequality and Lemma 7.2
   with exact constants.
-/

@[expose] public section

noncomputable section

namespace RoundDrop.Number

open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexOrder ENNReal

/-- Predicate that a real-valued function on `X` is measurable and uniformly bounded. -/
def IsBddMeasurable {X : Type*} [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  Measurable φ ∧ ∃ M : ℝ, ∀ y : X, |φ y| ≤ M

lemma isBddMeasurable_const {X : Type*} [MeasurableSpace X] (c : ℝ) :
    IsBddMeasurable (fun _ : X => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma IsBddMeasurable.sub {X : Type*} [MeasurableSpace X] {φ ψ : X → ℝ}
    (hφ : IsBddMeasurable φ) (hψ : IsBddMeasurable ψ) :
    IsBddMeasurable (fun y => φ y - ψ y) := by
  rcases hφ with ⟨hmφ, M₁, hM₁⟩
  rcases hψ with ⟨hmψ, M₂, hM₂⟩
  refine ⟨hmφ.sub hmψ, M₁ + M₂, fun y => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (hM₁ y) (hM₂ y))

lemma IsBddMeasurable.sqrt {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsBddMeasurable φ) :
    IsBddMeasurable (fun y => Real.sqrt (φ y)) := by
  rcases hφ with ⟨hmφ, M, hM⟩
  refine ⟨hmφ.sqrt, Real.sqrt (max M 0), fun y => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self (φ y)).trans ((hM y).trans (le_max_left M 0)))

lemma isBddMeasurable_of_Icc {X : Type*} [MeasurableSpace X] {χ : X → ℝ}
    (hm : Measurable χ) (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1) :
    IsBddMeasurable χ := by
  refine ⟨hm, 1, fun y => ?_⟩
  rw [abs_of_nonneg (h0 y)]
  exact h1 y

/-- Equational structural model for multiplication by bounded measurable real functions on the
one-particle Hilbert space `H`. Positivity and contraction bounds for `0 ≤ χ ≤ 1` are derived
algebraically via `Real.sqrt`. -/
structure PositionCalculus (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : Type*) [MeasurableSpace X] where
  /-- One-particle multiplication operator associated to a function `φ : X → ℝ`. -/
  mulOp : (X → ℝ) → (H →L[ℂ] H)
  /-- Multiplication by the constant `1` is the identity operator. -/
  mulOp_one : mulOp (fun _ => 1) = 1
  /-- Subtraction compatibility on bounded measurable functions. -/
  mulOp_sub : ∀ {φ ψ : X → ℝ}, IsBddMeasurable φ → IsBddMeasurable ψ →
    mulOp (fun y => φ y - ψ y) = mulOp φ - mulOp ψ
  /-- Multiplicativity on bounded measurable functions. -/
  mulOp_mul : ∀ {φ ψ : X → ℝ}, IsBddMeasurable φ → IsBddMeasurable ψ →
    mulOp (fun y => φ y * ψ y) = mulOp φ * mulOp ψ
  /-- Real-valued bounded measurable multipliers define self-adjoint operators. -/
  mulOp_isSelfAdjoint : ∀ {φ : X → ℝ}, IsBddMeasurable φ → IsSelfAdjoint (mulOp φ)

section PositionCalculusLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X : Type*} [MeasurableSpace X]

namespace PositionCalculus

/-- Any nonnegative bounded measurable function `φ ≥ 0` induces a positive operator `0 ≤ mulOp φ`,
proved algebraically by factoring `φ = √φ · √φ`. -/
lemma mulOp_nonneg (pos : PositionCalculus H X) {φ : X → ℝ} (hφ : IsBddMeasurable φ)
    (h0 : ∀ y, 0 ≤ φ y) :
    0 ≤ pos.mulOp φ := by
  let ψ : X → ℝ := fun y => Real.sqrt (φ y)
  have hψ : IsBddMeasurable ψ := hφ.sqrt
  have hsq : φ = fun y => ψ y * ψ y := by
    ext y
    exact (Real.mul_self_sqrt (h0 y)).symm
  have hsa : (pos.mulOp ψ).adjoint = pos.mulOp ψ := pos.mulOp_isSelfAdjoint hψ
  rw [ContinuousLinearMap.nonneg_iff_isPositive, hsq, pos.mulOp_mul hψ hψ]
  change (pos.mulOp ψ ∘L pos.mulOp ψ).IsPositive
  nth_rw 1 [← hsa]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (pos.mulOp ψ)

/-- For any measurable `χ : X → ℝ` with `0 ≤ χ ≤ 1`, `pos.mulOp χ` is a positive contraction. -/
lemma isPosContraction_mulOp (pos : PositionCalculus H X) {χ : X → ℝ}
    (hm : Measurable χ) (h0 : ∀ y, 0 ≤ χ y) (h1 : ∀ y, χ y ≤ 1) :
    IsPosContraction (pos.mulOp χ) := by
  have hbdd : IsBddMeasurable χ := isBddMeasurable_of_Icc hm h0 h1
  have h1bdd : IsBddMeasurable (fun _ : X => (1 : ℝ)) := isBddMeasurable_const 1
  refine ⟨pos.mulOp_nonneg hbdd h0, ?_⟩
  have hdiff : 0 ≤ pos.mulOp (fun y => 1 - χ y) :=
    pos.mulOp_nonneg (h1bdd.sub hbdd) (fun y => sub_nonneg.mpr (h1 y))
  rw [pos.mulOp_sub h1bdd hbdd, pos.mulOp_one] at hdiff
  exact sub_nonneg.mp hdiff

end PositionCalculus

end PositionCalculusLemmas

/-! ## Wave-function readout and joint position law -/

/-- Equational wave-function readout of a `j`-particle Hilbert space `Ej` as functions of `j`
variables `(x_1, …, x_j) : Fin j → X` taking values in a fixed Hilbert space `Val` with respect
to a `j`-particle reference measure `μj : Measure (Fin j → X)`. -/
structure PositionReadout {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {j : ℕ} {Ej : Type*} [NormedAddCommGroup Ej]
    [InnerProductSpace ℂ Ej] [CompleteSpace Ej] {X : Type*} [MeasurableSpace X]
    (C : OneCoordTensor H j Ej) (pos : PositionCalculus H X)
    (μj : Measure (Fin j → X)) (Val : Type*) [NormedAddCommGroup Val]
    [InnerProductSpace ℂ Val] [CompleteSpace Val] where
  /-- Pointwise representative `(x_1, …, x_j) ↦ f(x_1, …, x_j) ∈ Val` of `f : Ej`. -/
  val : Ej → (Fin j → X) → Val
  /-- Almost-everywhere additivity of wave-function evaluation. -/
  val_add : ∀ g₁ g₂ : Ej, ∀ᵐ x ∂μj, val (g₁ + g₂) x = val g₁ x + val g₂ x
  /-- Almost-everywhere scalar homogeneity of wave-function evaluation. -/
  val_smul : ∀ (c : ℂ) (g : Ej), ∀ᵐ x ∂μj, val (c • g) x = c • val g x
  /-- The Hilbert-space squared norm on `Ej` is the integral of `‖val g (x)‖²` under `μj`. -/
  norm_sq_eq_lintegral : ∀ g : Ej,
    ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ x : Fin j → X, ENNReal.ofReal (‖val g x‖ ^ 2) ∂μj
  /-- Coordinate multiplication: `coord r (mulOp φ)` multiplies the wave function by `φ(x_r)`. -/
  val_coord_mulOp : ∀ (r : Fin j) {φ : X → ℝ}, IsBddMeasurable φ → ∀ g : Ej,
    ∀ᵐ x ∂μj, val (C.coord r (pos.mulOp φ) g) x = (φ (x r) : ℂ) • val g x

section PositionLawAndFluctuations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {j : ℕ}
variable {Ej : Type*} [NormedAddCommGroup Ej] [InnerProductSpace ℂ Ej] [CompleteSpace Ej]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {X : Type*} [MeasurableSpace X]
variable {Val : Type*} [NormedAddCommGroup Val] [InnerProductSpace ℂ Val] [CompleteSpace Val]

namespace PositionReadout

variable {C : OneCoordTensor H j Ej} {pos : PositionCalculus H X} {μj : Measure (Fin j → X)}

/-- The joint position distribution of `(x_1, …, x_j)` with density `‖f(x_1, …, x_j)‖²` with
respect to `μj`. -/
def jointLaw (PR : PositionReadout C pos μj Val) (f : Ej) : Measure (Fin j → X) :=
  μj.withDensity (fun x => ENNReal.ofReal (‖PR.val f x‖ ^ 2))

lemma jointLaw_univ (PR : PositionReadout C pos μj Val) (f : Ej) :
    PR.jointLaw f Set.univ = ENNReal.ofReal (‖f‖ ^ 2) := by
  unfold jointLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← PR.norm_sq_eq_lintegral f]

/-- For a normalized `j`-particle vector `f` (`‖f‖ = 1`), `PR.jointLaw f` is a probability measure. -/
lemma isProbabilityMeasure_jointLaw (PR : PositionReadout C pos μj Val) {f : Ej}
    (hf1 : ‖f‖ = 1) :
    IsProbabilityMeasure (PR.jointLaw f) := by
  refine ⟨?_⟩
  rw [PR.jointLaw_univ f, hf1, one_pow, ENNReal.ofReal_one]

lemma jointLaw_real_le_one (PR : PositionReadout C pos μj Val) {f : Ej} (hf1 : ‖f‖ = 1)
    (E : Set (Fin j → X)) :
    (PR.jointLaw f).real E ≤ 1 := by
  have : IsProbabilityMeasure (PR.jointLaw f) := PR.isProbabilityMeasure_jointLaw hf1
  calc (PR.jointLaw f).real E
      ≤ (PR.jointLaw f).real Set.univ := measureReal_mono (Set.subset_univ E)
    _ = 1 := by simp [measureReal_def]

lemma val_zero_ae (PR : PositionReadout C pos μj Val) :
    ∀ᵐ x ∂μj, PR.val 0 x = 0 := by
  filter_upwards [PR.val_smul 0 0] with x hx
  simpa using hx

lemma val_sub_ae (PR : PositionReadout C pos μj Val) (g₁ g₂ : Ej) :
    ∀ᵐ x ∂μj, PR.val (g₁ - g₂) x = PR.val g₁ x - PR.val g₂ x := by
  filter_upwards [PR.val_add g₁ ((-1 : ℂ) • g₂), PR.val_smul (-1 : ℂ) g₂] with x hadd hsmul
  have heq : g₁ - g₂ = g₁ + (-1 : ℂ) • g₂ := by simp [sub_eq_add_neg]
  rw [heq, hadd, hsmul, neg_one_smul, ← sub_eq_add_neg]

lemma val_finset_sum_ae {ι : Type*} (PR : PositionReadout C pos μj Val) (s : Finset ι)
    (g : ι → Ej) :
    ∀ᵐ x ∂μj, PR.val (∑ i ∈ s, g i) x = ∑ i ∈ s, PR.val (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using PR.val_zero_ae
  | @insert a s ha ih =>
    filter_upwards [PR.val_add (g a) (∑ i ∈ s, g i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, hadd, hsum, Finset.sum_insert ha]

/-- The one-body operator `S(mulOp φ)` acts on wave-function values as multiplication by
`∑_{i=1}^j φ(x_i)`. -/
lemma val_oneBody_mulOp_ae (PR : PositionReadout C pos μj Val) {φ : X → ℝ}
    (hφ : IsBddMeasurable φ) (f : Ej) :
    ∀ᵐ x ∂μj, PR.val (C.oneBody (pos.mulOp φ) f) x =
      ((∑ i : Fin j, φ (x i) : ℝ) : ℂ) • PR.val f x := by
  have ha : C.oneBody (pos.mulOp φ) f = ∑ i : Fin j, C.coord i (pos.mulOp φ) f := by
    simp [OneCoordTensor.oneBody]
  rw [ha]
  have hsum := PR.val_finset_sum_ae Finset.univ (fun i : Fin j => C.coord i (pos.mulOp φ) f)
  have hall : ∀ᵐ x ∂μj, ∀ i : Fin j,
      PR.val (C.coord i (pos.mulOp φ) f) x = (φ (x i) : ℂ) • PR.val f x :=
    Filter.eventually_all.mpr fun i => PR.val_coord_mulOp i hφ f
  filter_upwards [hsum, hall] with x hx hxi
  rw [hx]
  calc ∑ i : Fin j, PR.val (C.coord i (pos.mulOp φ) f) x
      = ∑ i : Fin j, (φ (x i) : ℂ) • PR.val f x :=
        Finset.sum_congr rfl fun i _ => hxi i
    _ = (∑ i : Fin j, (φ (x i) : ℂ)) • PR.val f x := Finset.sum_smul.symm
    _ = ((∑ i : Fin j, φ (x i) : ℝ) : ℂ) • PR.val f x := by rw [Complex.ofReal_sum]

/-- Pointwise squared-norm identity for `(S(mulOp φ) - c • 1) f`. -/
lemma norm_sq_val_oneBody_sub_ae (PR : PositionReadout C pos μj Val) {φ : X → ℝ}
    (hφ : IsBddMeasurable φ) (c : ℝ) (f : Ej) :
    ∀ᵐ x ∂μj,
      ‖PR.val ((C.oneBody (pos.mulOp φ) - (c : ℂ) • (1 : Ej →L[ℂ] Ej)) f) x‖ ^ 2 =
        ((∑ i : Fin j, φ (x i)) - c) ^ 2 * ‖PR.val f x‖ ^ 2 := by
  have hsub := PR.val_sub_ae (C.oneBody (pos.mulOp φ) f) ((c : ℂ) • f)
  filter_upwards [hsub, PR.val_oneBody_mulOp_ae hφ f, PR.val_smul (c : ℂ) f] with x h1 h2 h3
  have happ : (C.oneBody (pos.mulOp φ) - (c : ℂ) • (1 : Ej →L[ℂ] Ej)) f =
      C.oneBody (pos.mulOp φ) f - (c : ℂ) • f := by
    rw [sub_apply, smul_apply, one_apply_eq_self]
  rw [happ, h1, h2, h3, ← sub_smul]
  have hcast : (((∑ i : Fin j, φ (x i) : ℝ) : ℂ) - (c : ℂ)) =
      (((∑ i : Fin j, φ (x i)) - c : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Second-moment Chebyshev / Markov bound for additive position observables**:
for any `f : Ej`, bounded measurable `φ : X → ℝ`, center `c : ℝ`, and threshold `δ > 0`,
`√(ℙ(|∑_i φ(x_i) - c| ≥ δ)) ≤ ‖(S(mulOp φ) - c) f‖ / δ`. -/
theorem sqrt_jointLaw_deviation_le (PR : PositionReadout C pos μj Val) {φ : X → ℝ}
    (hφ : IsBddMeasurable φ) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (f : Ej) :
    Real.sqrt ((PR.jointLaw f).real
        {x : Fin j → X | δ ≤ |(∑ i : Fin j, φ (x i)) - c|}) ≤
      ‖(C.oneBody (pos.mulOp φ) - (c : ℂ) • (1 : Ej →L[ℂ] Ej)) f‖ / δ := by
  set E : Set (Fin j → X) := {x : Fin j → X | δ ≤ |(∑ i : Fin j, φ (x i)) - c|}
  set g : Ej := (C.oneBody (pos.mulOp φ) - (c : ℂ) • (1 : Ej →L[ℂ] Ej)) f
  have hE_meas : MeasurableSet E := by
    have hsum_meas : Measurable (fun x : Fin j → X => |(∑ i : Fin j, φ (x i)) - c|) :=
      ((Finset.measurable_sum Finset.univ fun i _ =>
        hφ.1.comp (measurable_pi_apply i)).sub measurable_const).abs
    exact measurableSet_le measurable_const hsum_meas
  have hE_fin : PR.jointLaw f E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ E))
    rw [PR.jointLaw_univ f]
    exact ENNReal.ofReal_ne_top
  have hlin : ENNReal.ofReal (δ ^ 2) * PR.jointLaw f E ≤ ENNReal.ofReal (‖g‖ ^ 2) := by
    have hE_eq : PR.jointLaw f E = ∫⁻ x in E, ENNReal.ofReal (‖PR.val f x‖ ^ 2) ∂μj :=
      withDensity_apply _ hE_meas
    rw [hE_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, PR.norm_sq_eq_lintegral g]
    refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral E _)
    filter_upwards [ae_restrict_of_ae (PR.norm_sq_val_oneBody_sub_ae hφ c f),
      ae_restrict_mem hE_meas] with x hval hxE
    rw [← ENNReal.ofReal_mul (sq_nonneg δ)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hval]
    have hδ_sq : δ ^ 2 ≤ ((∑ i : Fin j, φ (x i)) - c) ^ 2 := by
      have habs : δ ≤ |(∑ i : Fin j, φ (x i)) - c| := hxE
      have h1 : δ ^ 2 ≤ |(∑ i : Fin j, φ (x i)) - c| ^ 2 :=
        pow_le_pow_left₀ hδ.le habs 2
      rwa [sq_abs] at h1
    exact mul_le_mul_of_nonneg_right hδ_sq (sq_nonneg _)
  have hreal_sq : δ ^ 2 * (PR.jointLaw f).real E ≤ ‖g‖ ^ 2 := by
    have hof : ENNReal.ofReal (δ ^ 2 * (PR.jointLaw f).real E) ≤ ENNReal.ofReal (‖g‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (sq_nonneg δ), ofReal_measureReal hE_fin]
      exact hlin
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖g‖)).mp hof
  have hsqrt := Real.sqrt_le_sqrt hreal_sq
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le, Real.sqrt_sq (norm_nonneg g)] at hsqrt
  exact (le_div_iff₀' hδ).mpr hsqrt

end PositionReadout

/-! ## Lemma 7.2 (`lem:fluct`) and sharper non-truncated variant -/

/-- **Sharper non-truncated fluctuation inequality**:
under the hypotheses of Lemma 7.2, avoiding truncation gives directly
`ℙ(|∑_i χ(x_i) - Tr(Π χ)| ≥ η j)^{1/2} ≤ 2 √(j (n_out + 1)) / (η j)`. -/
theorem fluctuation_prob_sqrt_le_sharp
    {C : OneCoordTensor H j Ej} {R : CARRep H F} (A : AntisymCARRep C R)
    {pos : PositionCalculus H X} {μj : Measure (Fin j → X)}
    (PR : PositionReadout C pos μj Val)
    (hj : 1 ≤ j) {f : Ej} (hf : f ∈ A.sector) (hf1 : ‖f‖ = 1)
    {Γ P : H →L[ℂ] H} (hΓ : IsOneRDM C f Γ) (hP : IsRankProj j P)
    {χ : X → ℝ} (hχm : Measurable χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    Real.sqrt ((PR.jointLaw f).real
        {x : Fin j → X |
          η * (j : ℝ) ≤ |(∑ i : Fin j, χ (x i)) - projTraceRe P (pos.mulOp χ)|}) ≤
      (2 * Real.sqrt ((j : ℝ) * (nOut j P Γ + 1))) / (η * (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hηj : 0 < η * (j : ℝ) := mul_pos hη hj_pos
  have hbdd : IsBddMeasurable χ := isBddMeasurable_of_Icc hχm hχ0 hχ1
  have hT : IsPosContraction (pos.mulOp χ) := pos.isPosContraction_mulOp hχm hχ0 hχ1
  have hcheb := PR.sqrt_jointLaw_deviation_le hbdd (projTraceRe P (pos.mulOp χ)) hηj f
  have hsec := A.norm_oneBody_sub_projTrace_le_of_isOneRDM hP hT hf hf1 hΓ
  exact hcheb.trans (div_le_div_of_nonneg_right hsec hηj.le)

/-- **Lemma 7.2 (`lem:fluct` of `round_drop.tex`, lines 599–612)** with general `Γ` satisfying
`IsOneRDM C f Γ`:
for any normalized `j`-particle antisymmetric vector `f` (`j ≥ 1`), rank-`j` projection `P`,
`n_out = j - Tr(P Γ)`, measurable `0 ≤ χ ≤ 1`, `η > 0`, and integer `k ≥ 1`,
`ℙ(|∑_i χ(x_i) - Tr(P χ)| ≥ η j)^{1/2} ≤ (n_out / k)^{1/2} + (2 k + 2 (j (k + 1))^{1/2}) / (η j)`. -/
theorem lemma_7_2_of_isOneRDM
    {C : OneCoordTensor H j Ej} {R : CARRep H F} (A : AntisymCARRep C R)
    {pos : PositionCalculus H X} {μj : Measure (Fin j → X)}
    (PR : PositionReadout C pos μj Val)
    (hj : 1 ≤ j) {f : Ej} (hf : f ∈ A.sector) (hf1 : ‖f‖ = 1)
    {Γ P : H →L[ℂ] H} (hΓ : IsOneRDM C f Γ) (hP : IsRankProj j P)
    {χ : X → ℝ} (hχm : Measurable χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt ((PR.jointLaw f).real
        {x : Fin j → X |
          η * (j : ℝ) ≤ |(∑ i : Fin j, χ (x i)) - projTraceRe P (pos.mulOp χ)|}) ≤
      Real.sqrt (nOut j P Γ / (k : ℝ)) +
        (2 * (k : ℝ) + 2 * Real.sqrt ((j : ℝ) * ((k : ℝ) + 1))) / (η * (j : ℝ)) := by
  set E : Set (Fin j → X) :=
    {x : Fin j → X | η * (j : ℝ) ≤ |(∑ i : Fin j, χ (x i)) - projTraceRe P (pos.mulOp χ)|}
  set n : ℝ := nOut j P Γ
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hηj : 0 < η * (j : ℝ) := mul_pos hη hj_pos
  by_cases hnk : n ≤ (k : ℝ)
  · have hsharp := fluctuation_prob_sqrt_le_sharp A PR hj hf hf1 hΓ hP hχm hχ0 hχ1 hη
    have hsqrt_le : Real.sqrt ((j : ℝ) * (n + 1)) ≤ Real.sqrt ((j : ℝ) * ((k : ℝ) + 1)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hj_pos.le)
    have hnum_le : 2 * Real.sqrt ((j : ℝ) * (n + 1)) ≤
        2 * (k : ℝ) + 2 * Real.sqrt ((j : ℝ) * ((k : ℝ) + 1)) := by
      linarith [hk_pos]
    have hdiv_le : (2 * Real.sqrt ((j : ℝ) * (n + 1))) / (η * (j : ℝ)) ≤
        (2 * (k : ℝ) + 2 * Real.sqrt ((j : ℝ) * ((k : ℝ) + 1))) / (η * (j : ℝ)) :=
      div_le_div_of_nonneg_right hnum_le hηj.le
    have h0 : 0 ≤ Real.sqrt (n / (k : ℝ)) := Real.sqrt_nonneg _
    linarith [hsharp, hdiv_le, h0]
  · have hnk' : (k : ℝ) < n := lt_of_not_ge hnk
    have hprob_le_one : Real.sqrt ((PR.jointLaw f).real E) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (PR.jointLaw_real_le_one hf1 E)
    have hone_le_div : (1 : ℝ) ≤ n / (k : ℝ) :=
      (one_le_div hk_pos).mpr hnk'.le
    have hone_le_sqrt : (1 : ℝ) ≤ Real.sqrt (n / (k : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hone_le_div
    have hfrac_nn : 0 ≤ (2 * (k : ℝ) + 2 * Real.sqrt ((j : ℝ) * ((k : ℝ) + 1))) / (η * (j : ℝ)) := by
      positivity
    linarith [hprob_le_one, hone_le_sqrt, hfrac_nn]

/-- **Lemma 7.2 (`lem:fluct` of `round_drop.tex`, lines 599–612)** using the canonical
one-particle density matrix `Γ = A.oneRDM f hf`:
for all `η > 0` and integers `k ≥ 1`,
`ℙ(|∑_i χ(x_i) - Tr(P χ)| ≥ η j)^{1/2} ≤ (n_out / k)^{1/2} + (2 k + 2 (j (k + 1))^{1/2}) / (η j)`. -/
theorem lemma_7_2
    {C : OneCoordTensor H j Ej} {R : CARRep H F} (A : AntisymCARRep C R)
    {pos : PositionCalculus H X} {μj : Measure (Fin j → X)}
    (PR : PositionReadout C pos μj Val)
    (hj : 1 ≤ j) {f : Ej} (hf : f ∈ A.sector) (hf1 : ‖f‖ = 1)
    {P : H →L[ℂ] H} (hP : IsRankProj j P)
    {χ : X → ℝ} (hχm : Measurable χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    let Γ := A.oneRDM f hf
    Real.sqrt ((PR.jointLaw f).real
        {x : Fin j → X |
          η * (j : ℝ) ≤ |(∑ i : Fin j, χ (x i)) - projTraceRe P (pos.mulOp χ)|}) ≤
      Real.sqrt (nOut j P Γ / (k : ℝ)) +
        (2 * (k : ℝ) + 2 * Real.sqrt ((j : ℝ) * ((k : ℝ) + 1))) / (η * (j : ℝ)) :=
  lemma_7_2_of_isOneRDM A PR hj hf hf1 (A.isOneRDM_oneRDM hf) hP hχm hχ0 hχ1 hη hk

/-- **Lemma 7.2 (`lem:fluct`)** written with real exponent `(1 / 2 : ℝ)` matching the printed
`(...)^{1/2}` notation in `round_drop.tex`. -/
theorem lemma_7_2_rpow
    {C : OneCoordTensor H j Ej} {R : CARRep H F} (A : AntisymCARRep C R)
    {pos : PositionCalculus H X} {μj : Measure (Fin j → X)}
    (PR : PositionReadout C pos μj Val)
    (hj : 1 ≤ j) {f : Ej} (hf : f ∈ A.sector) (hf1 : ‖f‖ = 1)
    {Γ P : H →L[ℂ] H} (hΓ : IsOneRDM C f Γ) (hP : IsRankProj j P)
    {χ : X → ℝ} (hχm : Measurable χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    ((PR.jointLaw f).real
        {x : Fin j → X |
          η * (j : ℝ) ≤ |(∑ i : Fin j, χ (x i)) - projTraceRe P (pos.mulOp χ)|}) ^
        ((1 : ℝ) / 2) ≤
      (nOut j P Γ / (k : ℝ)) ^ ((1 : ℝ) / 2) +
        (2 * (k : ℝ) + 2 * ((j : ℝ) * ((k : ℝ) + 1)) ^ ((1 : ℝ) / 2)) / (η * (j : ℝ)) := by
  simp_rw [← Real.sqrt_eq_rpow]
  exact lemma_7_2_of_isOneRDM A PR hj hf hf1 hΓ hP hχm hχ0 hχ1 hη hk

end PositionLawAndFluctuations

end RoundDrop.Number
