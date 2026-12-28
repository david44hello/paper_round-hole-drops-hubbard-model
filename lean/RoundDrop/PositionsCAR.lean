-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsResult
public import RoundDrop.NumberFiniteModel
public import HubbardRegion.Size.Bounds

/-!
# Projected hole positions

`from_signed` uses the continuum roundness result and the same size witness
as the projected theorem. Two inputs remain explicit. `CAR.Realization`
concerns finite antisymmetric functions, and `LargeCase` concerns only
clustered configurations in the expanding-torus limit.

For a finite limiting period, `select_path` keeps the microscopic event
when selecting individual terms of the signed readout. `Path.purity`
compares two opposite variations of the one-body kernel at different
particle numbers. `Path.Limit.select_basis` then produces occupied frames
converging to a minimizing tuple. `Window.mesh_brackets` transfers the
finite Euclidean tests to the lattice for every periodic ball at once.
-/

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

namespace CAR
open RoundDrop.Number HubbardRegion.Discrete HubbardRegion.Orbital
open scoped Matrix ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V] {sg : V → V → ℝ}
  {f : Finset V → ℂ} {χ : V → Spinor} {Ω : Finset V}

def test (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0

/-- The remaining finite realization problem is spinless. It asks for
the signed subset amplitudes in ordered coordinates with exactly their
correlation matrix and counting law. There is no energy or tail estimate
in this input. -/
def Realization : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (j : ℕ), 1 ≤ j → ∀ (sg : V → V → ℝ) (f : Finset V → ℂ), Normal sg j f →
      ∃ (ψ : ManyBody V ℂ j) (hψ : ψ ∈ antisymSector V ℂ j), ‖ψ‖ = 1 ∧
        (∀ v : OneParticle V,
          ((finiteAntisymCARRep V ℂ j).oneRDM ψ hψ v).ofLp = corr sg f *ᵥ v.ofLp) ∧
        ∀ (A : Finset V) (E : Set ℝ) [DecidablePred (· ∈ E)],
          ((finitePositionReadout V ℂ j).jointLaw ψ).real {x | (∑ i, test A (x i)) ∈ E} =
            ∑ X : Finset V, ‖f X‖^2 * (if count A X ∈ E then 1 else 0)

variable (F : Frame (truncate sg f χ Ω) j)

def scalar (i : Fin j) : OneParticle V :=
  WithLp.toLp 2 fun x => ⟪χ x,F.f i x⟫_ℂ

lemma scalar_off (i : Fin j) (x : V) (hx : x ∉ Ω) : scalar F i x = 0 := by
  change ⟪χ x,F.f i x⟫_ℂ = 0
  rw [F.family.off i x hx,inner_zero_right]

lemma scalar_value (i : Fin j) (x : V) : scalar F i x • χ x = F.f i x := by
  by_cases hx : x ∈ Ω
  · change ⟪χ x,F.f i x⟫_ℂ • χ x = _
    rw [← act_outer]
    have h := F.family.aligned i x
    simp only [truncate,compressed,hx,ite_true] at h
    exact congrArg (WithLp.toLp 2) h
  rw [scalar_off F i x hx,zero_smul,F.family.off i x hx]

lemma scalar_inner (hc : ∀ x, ‖χ x‖ = 1) (i k : Fin j) (x : V) :
    scalar F k x * conj (scalar F i x) = ⟪F.f i x,F.f k x⟫_ℂ := by
  rw [← scalar_value F i x,← scalar_value F k x,inner_smul_left,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hc]
  simp [mul_comm]

lemma scalar_ortho (hc : ∀ x, ‖χ x‖ = 1) : Orthonormal ℂ (scalar F) := by
  rw [orthonormal_iff_ite]
  intro i k
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,← F.family.ortho i k]
  simp only [Pi.star_apply,Complex.star_def,scalar_inner F hc]
  exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
    rw [F.family.off i x hx,inner_zero_left]).symm

lemma scalar_trace (hc : ∀ x, ‖χ x‖ = 1) (A : Finset V) :
    projTraceRe (rankProj (scalar F)) (finiteMulOp V (test A)) = traceOn F A := by
  rw [projTraceRe_eq_sum_orthonormal (scalar_ortho F hc) rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,RCLike.re_to_complex,Complex.re_sum]
  have he : A = Finset.univ.filter (fun x => x ∈ A) := by ext; simp
  conv_rhs => rw [he,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply,Complex.star_def,finiteMulOp_apply,mul_assoc,scalar_inner F hc,
    inner_self_eq_norm_sq_to_K]
  by_cases hx : x ∈ A <;> simp [test,hx,← Complex.ofReal_pow]

def restrictedVector (i : Fin j) (x : ↥Ω × Fin 2) := F.f i x.1.val x.2

lemma pull (i : Fin j) :
    (liftMatrix χ Ω)ᴴ *ᵥ restrictedVector F i = (scalar F i).ofLp := by
  funext x
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply,liftMatrix,Matrix.of_apply,restrictedVector,
    apply_ite (star : ℂ → ℂ),star_zero,ite_mul,zero_mul]
  by_cases hx : x ∈ Ω
  · rw [Finset.sum_eq_single_of_mem (⟨x,hx⟩ : ↥Ω) (Finset.mem_univ _)]
    · change _ = ⟪χ x,F.f i x⟫_ℂ
      simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
    intro y _ hy
    have hne : y.val ≠ x := fun h => hy (Subtype.ext h)
    simp [hne]
  rw [scalar_off F i x hx]
  exact Finset.sum_eq_zero fun y _ => by simp [show y.val ≠ x from fun h => hx (h ▸ y.property)]

lemma image (i : Fin j) : liftMatrix χ Ω *ᵥ (scalar F i).ofLp = restrictedVector F i := by
  funext ⟨x,a⟩
  have h := congrArg (fun v : Spinor => v a) (scalar_value F i x.val)
  simpa [Matrix.mulVec,dotProduct,liftMatrix,ite_mul,restrictedVector,mul_comm] using h

lemma occupation (hc : ∀ x, ‖χ x‖ = 1) (Γ : OneParticle V →L[ℂ] OneParticle V)
    (hΓ : ∀ v : OneParticle V, (Γ v).ofLp = corr sg f *ᵥ v.ofLp) :
    nOut j (rankProj (scalar F)) Γ = F.loss := by
  let B := liftMatrix χ Ω
  have he : restricted (truncate sg f χ Ω) = B * corr sg f * Bᴴ := by
    ext ⟨x,a⟩ ⟨y,b⟩
    change (truncate sg f χ Ω).Γ x.val y.val a b = _
    refine Eq.trans ?_ (lift_formula _ χ Ω x y a b).symm
    have hx : x.val ∈ Ω := x.property
    have hy : y.val ∈ Ω := y.property
    simp [truncate,compressed,hx,hy,Matrix.vecMulVec_apply]
  have h (i : Fin j) : ⟪scalar F i,Γ (scalar F i)⟫_ℂ = (F.ν i : ℂ) := by
    let v := restrictedVector F i
    have hv : Bᴴ *ᵥ v = (scalar F i).ofLp := pull F i
    have hν : B *ᵥ (Γ (scalar F i)).ofLp = (F.ν i : ℂ) • v := by
      rw [hΓ,← hv,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
      have hk : B * corr sg f * Bᴴ = restricted (truncate sg f χ Ω) := he.symm
      erw [hk]
      exact F.eigen i
    have hu : v ⬝ᵥ star v = 1 := by
      have hg := (scalar_ortho F hc).1 i
      have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (scalar F i)
      rw [hg,EuclideanSpace.inner_eq_star_dotProduct,← hv,Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose,dotProduct_comm,← Matrix.dotProduct_mulVec,hv] at hh
      rw [show B *ᵥ (scalar F i).ofLp = v from image F i,dotProduct_comm] at hh
      simpa using hh
    rw [EuclideanSpace.inner_eq_star_dotProduct,← hv,Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose,dotProduct_comm,← Matrix.dotProduct_mulVec,hν,
      dotProduct_comm,smul_dotProduct,hu]
    simp
  rw [nOut,projTraceRe_eq_sum_orthonormal (scalar_ortho F hc) rfl,Frame.loss,Finset.sum_sub_distrib]
  simp [h]

/-- A spinless realization suffices. Alignment pulls the selected spinor
frame back isometrically, preserving both its position trace and its loss
in the *untruncated* state. -/
theorem deviation (hr : Realization) (d : Dim) : FrameDeviation d := by
  classical
  intro j hj s u Ω F A η hη k hk
  let : MeasurableSpace (Sites d s) := ⊤
  obtain ⟨ψ,hψ,h1,hΓ,hlaw⟩ := hr (Sites d s) j hj u.sg u.f u.norm
  let G : Frame (truncate u.sg u.f u.χ Ω) j := F
  have hp := isRankProj_rankProj (scalar_ortho G u.unit)
  have h0 (x) : 0 ≤ test A x := by unfold test; split <;> norm_num
  have hu (x) : test A x ≤ 1 := by unfold test; split <;> norm_num
  have hb := concrete_finite_lemma_7_2 hj hψ h1 hp h0 hu hη hk
  dsimp only at hb
  rw [scalar_trace G u.unit,occupation G u.unit _ hΓ] at hb
  let E := {t : ℝ | η * (j:ℝ) ≤ |t - traceOn G A|}
  have he : chance u (fun X => η*j ≤ |count A X - traceOn F A|) =
      ((finitePositionReadout (Sites d s) ℂ j).jointLaw ψ).real
        {x | (∑ i, test A (x i)) ∈ E} := by
    rw [hlaw]
    unfold chance mean
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only [weightsOf]
    by_cases h : count A X ∈ E
    · rw [ite_eq_left h,ite_eq_left (show η*j ≤ |count A X - traceOn F A| from h)]
    · rw [ite_eq_right h,ite_eq_right (show ¬η*j ≤ |count A X - traceOn F A| from h)]
  rw [he]
  exact hb

end CAR

theorem from_realization {C : ℝ} (hc : SizeConstant d C) (hb : SurfaceOrder d)
    (hr : RoundTheorem d) (hcar : CAR.Realization)
    (hlarge : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, LargeCase d C j ζ) :
    ProjectedPositionsAt d C :=
  from_round hc hb hr (CAR.deviation hcar d) hlarge

/-- Discharge the two coarse energy bounds directly with F. -/
theorem from_signed {C : ℝ} (hc : SizeConstant d C) (hr : RoundTheorem d)
    (hcar : CAR.Realization)
    (hlarge : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j in atTop, LargeCase d C j ζ) :
    ProjectedPositionsAt d C := by
  apply from_realization hc _ hr hcar hlarge
  obtain ⟨c,B,h⟩ := Size.energy_bounds d
  refine ⟨B,h.pos.trans h.large,fun j hj => ⟨?_,h.high j hj⟩⟩
  exact (le_add_of_nonneg_right (mul_nonneg h.pos.le (scale_pos d hj).le)).trans (h.low j hj)

end RoundDrop.Positions
