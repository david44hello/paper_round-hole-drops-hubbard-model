-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.NumberFiniteModel
public import HubbardRegion.Orbital.Pauli

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.CAR

open MeasureTheory HubbardRegion.Orbital HubbardDoping.Body RoundDrop.Number
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V] {j m : ℕ} {sg : V → V → ℝ}
  {f g : Finset V → ℂ}

/-- Fix the first coordinate, retaining exactly the convention of the
signed correlation matrix. Repeated sites give zero. -/
def slice (sg : V → V → ℝ) (f : Finset V → ℂ) (x : V) (Y : Finset V) :=
  amp sg f Y x

/-- Each recursion step accounts for the number of choices of the next
site. In total the normalization is the inverse square root of j!. -/
def factor (m : ℕ) : ℂ := (Real.sqrt ((m:ℝ)+1) : ℂ)⁻¹

def ordered (sg : V → V → ℝ) : ∀ j : ℕ, (Finset V → ℂ) → (Fin j → V) → ℂ
  | 0, f, _ => f ∅
  | m+1, f, z => factor m * ordered sg m (slice sg f (z 0)) (Fin.tail z)

def state (sg : V → V → ℝ) (j : ℕ) (f : Finset V → ℂ) : ManyBody V ℂ j :=
  WithLp.toLp 2 (ordered sg j f)

omit [Fintype V] in
lemma ordered_cons (x : V) (z : Fin m → V) :
    ordered sg (m+1) f (Fin.cons x z) = factor m * ordered sg m (slice sg f x) z := by
  simp [ordered]

omit [Fintype V] in
lemma ordered_neg (z : Fin m → V) : ordered sg m (-f) z = -ordered sg m f z := by
  induction m generalizing f with
  | zero => simp [ordered]
  | succ m ih =>
    have he (x : V) : slice sg (-f) x = -slice sg f x := by
      funext Y
      by_cases h : x ∈ Y <;> simp [slice,amp,h]
    rw [ordered,ordered,he,ih,mul_neg]

omit [Fintype V] in
lemma slice_anti (ha : ∀ z x, z ≠ x → sg x z = -sg z x) (f : Finset V → ℂ) (x y : V) :
    slice sg (slice sg f x) y = -slice sg (slice sg f y) x := by
  funext Y
  by_cases he : x = y
  · subst y
    simp [slice,amp]
  by_cases hx : x ∈ Y
  · simp [slice,amp,hx]
  by_cases hy : y ∈ Y
  · simp [slice,amp,hy]
  simp only [slice,amp,Pi.neg_apply,Finset.mem_insert,he,Ne.symm he,hx,hy,
    or_self,↓reduceIte,Finset.prod_insert hx, Finset.prod_insert hy,smul_eq_mul,Complex.ofReal_mul]
  rw [ha x y he,Complex.ofReal_neg,Finset.insert_comm x y]
  ring

omit [Fintype V] [DecidableEq V] in
lemma tail_swap (z : Fin (m+1) → V) (a b : Fin m) :
    Fin.tail (z ∘ Equiv.swap a.succ b.succ) = Fin.tail z ∘ Equiv.swap a b := by
  funext i
  change z (Equiv.swap a.succ b.succ i.succ) = z (Equiv.swap a b i).succ
  rw [(Fin.succ_injective m).map_swap]

omit [Fintype V] in
lemma adjacent (ha : ∀ z x, z ≠ x → sg x z = -sg z x)
    (f : Finset V → ℂ) (z : Fin (m+1) → V) (i : Fin m) :
    ordered sg (m+1) f (z ∘ Equiv.swap i.castSucc i.succ) = -ordered sg (m+1) f z := by
  induction m generalizing f with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      let τ := Equiv.swap (0 : Fin (m+2)) (Fin.succ 0)
      have ht : Fin.tail (Fin.tail (z ∘ τ)) = Fin.tail (Fin.tail z) := by
        funext l
        change z (τ l.succ.succ) = z l.succ.succ
        rw [show τ l.succ.succ = l.succ.succ from Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero l (Fin.succ_injective _ h))]
      have h₁ : (z ∘ τ) 0 = z (Fin.succ 0) := by simp [τ]
      have h₂ : Fin.tail (z ∘ τ) 0 = z 0 := by simp [τ,Fin.tail]
      change ordered sg (m+2) f (z ∘ τ) = _
      simp only [ordered,ht,h₁,h₂]
      rw [slice_anti ha, ordered_neg, mul_neg, mul_neg]
      rfl
    | succ i =>
      have hz : (z ∘ Equiv.swap i.castSucc.succ i.succ.succ) 0 = z 0 := by
        rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero _))
          (Ne.symm (Fin.succ_ne_zero _))]
      conv_rhs => rw [ordered]
      rw [Fin.castSucc_succ,ordered,hz,tail_swap,ih,mul_neg]

/- The orientation of each unordered pair is independent. Antisymmetry
of the sign on distinct sites suffices for every coordinate permutation. -/
omit [Fintype V] in
lemma ordered_perm (ha : ∀ z x, z ≠ x → sg x z = -sg z x)
    (f : Finset V → ℂ) (σ : Equiv.Perm (Fin (m+1))) (z : Fin (m+1) → V) :
    ordered sg (m+1) f (z ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ordered sg (m+1) f z := by
  let S : Submonoid (Equiv.Perm (Fin (m+1))) :=
    { carrier := {τ | ∀ w, ordered sg (m+1) f (w ∘ τ) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ordered sg (m+1) f w}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha' hb' w
        change ordered sg (m+1) f ((w ∘ a) ∘ b) = _
        rw [hb',ha',map_mul,Units.val_mul,Int.cast_mul]
        ring }
  have hS : S = ⊤ := by
    apply top_unique
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ m,Submonoid.closure_le]
    rintro _ ⟨i,rfl⟩ w
    have hi : i.castSucc ≠ i.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
    simp [adjacent ha,Equiv.Perm.sign_swap hi]
  have hm : σ ∈ S := by rw [hS]; exact Submonoid.mem_top _
  exact hm z

lemma state_antisym (ha : ∀ z x, z ≠ x → sg x z = -sg z x) :
    state sg (m+1) f ∈ antisymSector V ℂ (m+1) := by
  intro σ
  rw [unit_zsmul_eq_smul]
  exact PiLp.ext fun z => ordered_perm ha f σ z

end RoundDrop.Positions.CAR
