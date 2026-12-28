-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalFrame

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {d : Dim} {j m n : ℕ} {F : Tuple d j} {G : Tuple d m}

/-- Find a unitary change of coordinates whose first column is annihilated
by a rectangular matrix with fewer rows than columns. -/
lemma kernel_column (B : Matrix (Fin m) (Fin (n+1)) ℂ) (hlt : m < n+1) :
    ∃ A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ, Aᴴ * A = 1 ∧
      ∀ i, (B * A) i 0 = 0 := by
  let L := Matrix.toEuclideanLin B
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let u := (‖v‖ : ℂ)⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hker : L u = 0 := LinearMap.mem_ker.mp ((LinearMap.ker L).smul_mem _ hv)
  have ho : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict (fun _ => u)) := by
    refine ⟨fun _ => hu, fun i k hik => ?_⟩
    exact False.elim (hik (Subtype.ext (i.property.trans k.property.symm)))
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have h0 : b 0 = u := hb 0 rfl
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of fun i k => b k i
  refine ⟨A,?_,fun i => ?_⟩
  · ext i k
    rw [← inner_matrix_col_col]
    change ⟪b i,b k⟫_ℂ = _
    rw [orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  · simp only [Matrix.mul_apply, A, Matrix.of_apply, h0]
    exact congrArg (fun w : EuclideanSpace ℂ (Fin m) => w i) hker

lemma Frame.rotate (h : Frame F G) {A : Matrix (Fin m) (Fin m) ℂ} (hu : Aᴴ * A = 1) :
    Frame F (corrected A G) := by
  refine ⟨corrected_h1 h.sob A, ?_, ?_⟩
  · rw [corrected_gram h.sob, h.orth, Matrix.mul_one, hu]
  filter_upwards [h.fixed] with x hx i
  change fibreMap F x (mix A (fun k => G.value k x) i) = _
  change ∀ i, fibreMap F x (G.value i x) = G.value i x at hx
  simp only [corrected, mix, map_sum, map_smul, hx]

/-- Rotate the larger frame so that its first vector may be moved over to
the smaller frame without disturbing orthonormality. -/
lemma rotation_first {H : Tuple d (n+1)}
    (hg : Frame F G) (hh : Frame F H) (hlt : m < n+1) :
    ∃ A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ, Aᴴ * A = 1 ∧
      ∀ i, (∫ x, ⟪G.value i x, (corrected A H).value 0 x⟫_ℂ) = 0 := by
  let B : Matrix (Fin m) (Fin (n+1)) ℂ :=
    Matrix.of fun i k => ∫ x, ⟪G.value i x,H.value k x⟫_ℂ
  obtain ⟨A,hu,h0⟩ := kernel_column B hlt
  refine ⟨A, hu, fun i => ?_⟩
  simp only [corrected, mix, inner_sum, inner_smul_right]
  have hi (k : Fin (n+1)) : Integrable (fun x => A k 0 * ⟪G.value i x,H.value k x⟫_ℂ) volume :=
    (pairing (hg.sob i).1 (hh.sob k).1).const_mul _
  rw [integral_finsetSum _ (fun k _ => hi k), ← h0 i, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, mul_comm]
  rfl

lemma Frame.rotate_le [NeZero m] (hg : Frame F G) (hf : Admissible (whole d) F)
    {A : Matrix (Fin m) (Fin m) ℂ} (hu : Aᴴ * A = 1) :
    kinetic (whole d) (corrected A G) ≤ kinetic (whole d) G := by
  have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hu,norm_one,← sq] at hnorm
  exact (kinetic_mix A hg.sob (hg.fibres hf.2.2).1).trans_eq (by rw [← hnorm,one_mul])

lemma orthogonal_first {H : Tuple d (n+1)} (hf : Admissible (whole d) F)
    (hg : Frame F G) (hh : Frame F H) (hlt : m < n+1) :
    ∃ T : Tuple d (n+1), Frame F T ∧ kinetic (whole d) T ≤ kinetic (whole d) H ∧
      ∀ i, (∫ x, ⟪G.value i x, T.value 0 x⟫_ℂ) = 0 := by
  obtain ⟨A,hu,h0⟩ := rotation_first hg hh hlt
  exact ⟨_,hh.rotate hu,hh.rotate_le hf hu,h0⟩

def prepend (H : Tuple d (n+1)) (G : Tuple d m) : Tuple d (m+1) where
  value := Fin.cons (H.value 0) G.value
  grad := Fin.cons (H.grad 0) G.grad

def rest (H : Tuple d (n+1)) : Tuple d n where
  value i := H.value i.succ
  grad i := H.grad i.succ

lemma rest_frame {H : Tuple d (n+1)} (hh : Frame F H) : Frame F (rest H) := by
  refine ⟨fun i => hh.sob i.succ, ?_, hh.fixed.mono fun _ hx i => hx i.succ⟩
  ext i k
  change gram (whole d) H i.succ k.succ = _
  simp [hh.orth, Matrix.one_apply]

lemma prepend_frame {H : Tuple d (n+1)} (hg : Frame F G) (hh : Frame F H)
    (h0 : ∀ i, (∫ x, ⟪G.value i x,H.value 0 x⟫_ℂ) = 0) : Frame F (prepend H G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hh.sob 0
    | succ i => exact hg.sob i
  · ext i k
    cases i using Fin.cases <;> cases k using Fin.cases
    · change gram (whole d) H 0 0 = _
      simp [hh.orth]
    · rename_i k
      change (∫ x, ⟪H.value 0 x,G.value k x⟫_ℂ) = _
      simp_rw [← inner_conj_symm (H.value 0 _) (G.value k _)]
      rw [integral_conj, h0]
      simp [(Fin.succ_ne_zero k).symm]
    · rename_i i
      change (∫ x, ⟪G.value i x,H.value 0 x⟫_ℂ) = _
      simp [h0]
    · rename_i i k
      change gram (whole d) G i k = _
      simp [hg.orth, Matrix.one_apply]
  · filter_upwards [hg.fixed, hh.fixed] with x hx hy i
    cases i using Fin.cases with
    | zero => exact hy 0
    | succ i => exact hx i

/-- Finite-dimensional variational exchange, including the empty smaller frame.
The two middle trials together cost at most the original pair. -/
theorem exchange (hf : Competitor (whole d) F) {p q : ℝ}
    (hp : p ∈ energiesOn F m) (hq : q ∈ energiesOn F (m+2)) :
    ∃ u ∈ energiesOn F (m+1), ∃ v ∈ energiesOn F (m+1), u + v ≤ p + q := by
  obtain ⟨G,hg,rfl⟩ := frame_of_mem hp
  obtain ⟨H,hh,rfl⟩ := frame_of_mem hq
  obtain ⟨T,ht,hle,h0⟩ := orthogonal_first hf.1 hg hh (by omega)
  have hu := prepend_frame hg ht h0
  have hv := rest_frame ht
  refine ⟨_,hu.mem hf,_,hv.mem hf, le_trans ?_ (add_le_add le_rfl hle)⟩
  rw [hu.trace hf.1, hv.trace hf.1, hg.trace hf.1, ht.trace hf.1,
    Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => orbitalCost F (T.grad i))]
  simp only [prepend, rest, Fin.cons_zero, Fin.cons_succ]
  exact le_of_eq (by abel)

end Variational
end RoundDrop
