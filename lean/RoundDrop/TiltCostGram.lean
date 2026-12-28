-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostLattice
public import HubbardPlane.Limit.PairTerm
import all HubbardFerro.Typical.Section41Mid

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open scoped Matrix
open HubbardPlane (sq2)

/-- Finite lattice spinors, before forming the density matrix.
The Bessel bound permits a common contraction in sampling. -/
structure Family (d : Dim) (j : ℕ) where
  Ω : Finset (Site d)
  χ : Site d → Fin 2 → ℂ
  ψ : Fin j → Site d → Fin 2 → ℂ
  unit : ∀ x ∈ Ω, ∑ k, ‖χ x k‖ ^ 2 = 1
  off : ∀ i x, x ∉ Ω → ψ i x = 0
  align : ∀ i x, x ∈ Ω → rankOneProj (χ x) *ᵥ ψ i x = ψ i x
  bessel : ∀ φ : Site d → Fin 2 → ℂ,
    ∑ i, ‖∑ x ∈ Ω, star (φ x) ⬝ᵥ ψ i x‖ ^ 2 ≤ ∑ x ∈ Ω, sq2 (φ x)

namespace Family
variable {j : ℕ} (F : Family d j)

def densityMatrix : Matrix (↥F.Ω × Fin 2) (↥F.Ω × Fin 2) ℂ :=
  Matrix.of fun p q => ∑ i, F.ψ i p.1.1 p.2 * star (F.ψ i q.1.1 q.2)

/-- Use the signed Gram-matrix lemmas from the earlier window argument. -/
lemma valid : IsAdmissibleGamma F.Ω F.χ F.densityMatrix :=
  HubbardFerro.Assembly.gramMat_admissible F.Ω F.χ F.ψ F.unit F.align F.bessel

def sample : Sample d := ⟨F.Ω,F.χ,F.densityMatrix,F.unit,F.valid⟩

lemma trace : F.sample.mass = ∑ i, ∑ x ∈ F.Ω, sq2 (F.ψ i x) :=
  HubbardFerro.Assembly.gramMat_trace_re F.Ω F.ψ

def proj (x : Site d) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x ∈ F.Ω then rankOneProj (F.χ x) else 0

def signed (x : Site d) : Matrix (Fin 2) (Fin 2) ℂ :=
  if d = .d3 then F.proj x else HubbardPlane.signN (F.proj x)

def coeff (d : Dim) : ℝ := if d = .d3 then 1/2 else 1/4

def step (a : Fin d.toNat) (s : ℕ) : Site d := Pi.single a (s : ℤ)

lemma kinetic (R : ℝ) (s₀ : ℕ) :
    F.sample.kinetic R s₀ =
      R^2 * ∑ a, scaleAvg 1 s₀ fun s => (1 / (s : ℝ)^2) *
        ∑ i, ∑' x, sq2 (F.ψ i (x + step a s) - F.ψ i x) :=
  congrArg (R^2 * ·) (HubbardFerro.Assembly.momTrace_multiW_gramMat d 1 s₀ F.Ω F.ψ F.off)

lemma turn (R : ℝ) (s₀ : ℕ) :
    F.sample.normal R s₀ =
      R^2 * (coeff d * ∑ a, scaleAvg 1 s₀ fun s => (1 / (s : ℝ)^2) *
        ∑ i, ∑ x ∈ F.Ω, (2 * sq2 (F.ψ i x) -
          (star (F.ψ i x) ⬝ᵥ F.signed (x + step a s) *ᵥ F.ψ i x).re -
          (star (F.ψ i x) ⬝ᵥ F.signed (x - step a s) *ᵥ F.ψ i x).re)) :=
  congrArg (R^2 * ·) (HubbardFerro.Assembly.turnW_gramMat d 1 s₀ F.Ω F.χ F.ψ)

lemma proj_fix (i : Fin j) (x : Site d) : F.proj x *ᵥ F.ψ i x = F.ψ i x := by
  by_cases h : x ∈ F.Ω
  · simpa only [proj,ite_eq_left h] using F.align i x h
  simp [F.off i x h]

lemma proj_inside {x : Site d} (hx : x ∈ F.Ω) :
    HubbardTexture.IsProj (F.proj x) ∧ (F.proj x).trace = 1 := by
  rw [proj,ite_eq_left hx]
  exact HubbardFerro.Assembly.rankOneProj_isProj (F.unit x hx)

/-- The two-dimensional sign matrix is zero outside the occupied cells.
Consequently a single endpoint there carries only half weight. -/
def weight (x : Site d) : ℝ := if x ∈ F.Ω ∨ d = .d3 then 1 else 1/2

lemma site_identity (x : Site d) (v : Fin 2 → ℂ) :
    coeff d * (sq2 v - (star v ⬝ᵥ F.signed x *ᵥ v).re) =
      1/2 * (F.weight x * sq2 (v - F.proj x *ᵥ v)) := by
  by_cases h : x ∈ F.Ω
  · obtain ⟨hp,ht⟩ := F.proj_inside h
    rw [HubbardPlane.sq2_sub_proj hp]
    by_cases hd : d = .d3
    · simp only [weight,h,true_or,coeff,signed,hd,↓reduceIte,one_mul,
        HubbardPlane.dot_proj_re hp]
    simp only [weight,h,true_or,coeff,signed,ite_eq_right hd,ite_true,one_mul,
      HubbardPlane.signN,ht,one_smul,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,Complex.sub_re,
      HubbardPlane.dot_self_re]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,Complex.re_ofReal_mul,
      HubbardPlane.dot_proj_re hp]
    ring
  by_cases hd : d = .d3 <;> simp [weight,h,hd,coeff,signed,proj,HubbardPlane.signN]
  ring

/-- On an aligned family the loss of projection at a neighboring site
is exactly a projected finite difference. -/
lemma normal_identity (i : Fin j) (x y : Site d) :
    coeff d * (sq2 (F.ψ i x) - (star (F.ψ i x) ⬝ᵥ F.signed y *ᵥ F.ψ i x).re) =
      1/2 * (F.weight y *
        sq2 ((F.ψ i x - F.ψ i y) - F.proj y *ᵥ (F.ψ i x - F.ψ i y))) := by
  rw [F.site_identity,Matrix.mulVec_sub,F.proj_fix,sub_sub_sub_cancel_right]

end Family
end RoundDrop.TiltCost
