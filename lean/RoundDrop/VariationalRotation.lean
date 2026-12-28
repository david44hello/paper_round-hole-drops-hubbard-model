-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalExchange

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho
open scoped Matrix Matrix.Norms.L2Operator

variable {d : Dim} {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}

lemma unitary_mul (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ha,
    Matrix.one_mul, hb]

lemma corrected_mul (A B : Matrix (Fin m) (Fin m) ℂ) (G : Tuple d m) :
    corrected (A * B) G = corrected B (corrected A G) := by
  have h (v : Fin m → Spinor) (i : Fin m) :
      mix (A * B) v i = mix B (mix A v) i := by
    simp only [mix,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  exact congrArg₂ HubbardRegion.Field.mk (funext fun i => funext fun x => h (fun k => G.value k x) i)
    (funext fun i => funext fun a => funext fun x => h (fun k => G.grad k a x) i)

lemma corrected_one (G : Tuple d m) : corrected 1 G = G := by
  have h (v : Fin m → Spinor) (i : Fin m) : mix 1 v i = v i := by
    simp [mix,Matrix.one_apply]
  exact congrArg₂ HubbardRegion.Field.mk (funext fun i => funext fun x => h (fun k => G.value k x) i)
    (funext fun i => funext fun a => funext fun x => h (fun k => G.grad k a x) i)

lemma density_rotate [NeZero m] (ha : Aᴴ * A = 1) (G : Tuple d m) :
    density (corrected A G) = density G := by
  have hle {B : Matrix (Fin m) (Fin m) ℂ} (hb : Bᴴ * B = 1) (H : Tuple d m) :
      density (corrected B H) ≤ density H := by
    have hn := Matrix.l2_opNorm_conjTranspose_mul_self B
    rw [hb,norm_one,← sq] at hn
    intro x
    exact (mix_bound B (fun i => H.value i x)).trans_eq (by rw [← hn,one_mul]; rfl)
  refine le_antisymm (hle ha G) ?_
  have hv : A * Aᴴ = 1 := mul_eq_one_comm.mp ha
  have h := hle (B := Aᴴ) (by rw [Matrix.conjTranspose_conjTranspose,hv]) (corrected A G)
  rwa [← corrected_mul,hv,corrected_one] at h

/-- Act on all but the newly added orbital. -/
def keepFirst (A : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  Matrix.of (Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (A i)))

lemma keepFirst_unitary (ha : Aᴴ * A = 1) : (keepFirst A)ᴴ * keepFirst A = 1 := by
  ext i k
  cases i using Fin.cases <;> cases k using Fin.cases
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, keepFirst]
  · rename_i k
    simp [Matrix.mul_apply, Fin.sum_univ_succ, keepFirst, (Fin.succ_ne_zero k).symm]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, keepFirst]
  · rename_i i k
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, keepFirst, Matrix.one_apply] using
      congrFun (congrFun ha i) k

lemma rest_keepFirst (A : Matrix (Fin m) (Fin m) ℂ) (G : Tuple d (m+1)) :
    rest (corrected (keepFirst A) G) = corrected A (rest G) := by
  have h (v : Fin (m+1) → Spinor) (i : Fin m) :
      mix (keepFirst A) v i.succ = mix A (fun k => v k.succ) i := by
    simp [mix,Fin.sum_univ_succ,keepFirst]
  exact congrArg₂ HubbardRegion.Field.mk (funext fun i => funext fun x => h (fun k => G.value k x) i)
    (funext fun i => funext fun a => funext fun x => h (fun k => G.grad k a x) i)

def reverseColumns (A : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i k => A i k.rev

lemma reverse_unitary (ha : Aᴴ * A = 1) : (reverseColumns A)ᴴ * reverseColumns A = 1 := by
  ext i k
  change (Aᴴ * A) i.rev k.rev = _
  simp only [ha,Matrix.one_apply,Fin.rev_injective.eq_iff]

end Variational
end RoundDrop
