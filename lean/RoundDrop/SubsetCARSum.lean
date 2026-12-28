-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SubsetCARWave

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.CAR

open MeasureTheory HubbardRegion.Orbital HubbardDoping.Body RoundDrop.Number
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V] {j m : ℕ} {sg : V → V → ℝ}
  {f g : Finset V → ℂ}

def FixedSize (j : ℕ) (f : Finset V → ℂ) : Prop :=
  ∀ X, X.card ≠ j → f X = 0

omit [Fintype V] in
lemma FixedSize.slice (h : FixedSize (m+1) f) (x : V) :
    FixedSize m (CAR.slice sg f x) := by
  intro Y hY
  by_cases hx : x ∈ Y
  · simp [CAR.slice,amp,hx]
  have he : (insert x Y).card ≠ m+1 := by
    rw [Finset.card_insert_of_notMem hx]
    exact Nat.succ_ne_succ_iff.mpr hY
  simp [CAR.slice,amp,hx,h _ he]

/-- Toggle membership of a particular site. -/
def toggle (x : V) (Y : Finset V) : Finset V :=
  if x ∈ Y then Y.erase x else insert x Y

omit [Fintype V] in
lemma toggle_involutive (x : V) : Function.Involutive (toggle x) := by
  intro Y
  by_cases h : x ∈ Y
  · simp [toggle,h,Finset.insert_erase h]
  · simp [toggle,h,Finset.erase_insert h]

lemma sum_over_insertions (P : Finset V → ℂ) :
    (∑ x : V, ∑ Y : Finset V, if x ∈ Y then 0 else P (insert x Y)) =
      ∑ X : Finset V, (X.card : ℂ) * P X := by
  have h (x : V) :
      (∑ Y : Finset V, if x ∈ Y then 0 else P (insert x Y)) =
        ∑ X : Finset V, if x ∈ X then P X else 0 := by
    let e := (toggle_involutive x).toPerm
    refine (Equiv.sum_comp e (fun Y => if x ∈ Y then (0:ℂ) else P (insert x Y))).symm.trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    change (if x ∈ toggle x X then 0 else P (insert x (toggle x X))) = _
    by_cases hx : x ∈ X <;> simp [toggle,hx]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_filter]
  simp

omit [Fintype V] in
lemma slice_pair (hs : ∀ z x, sg z x * sg z x = 1)
    (x : V) (Y : Finset V) (hx : x ∉ Y) :
    slice sg f x Y * conj (slice sg g x Y) =
      f (insert x Y) * conj (g (insert x Y)) := by
  let s := ∏ z ∈ Y, sg z x
  have he : s * s = 1 := by
    unfold s
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun z _ => hs z x
  have h : (s:ℂ) * s = 1 := by exact_mod_cast he
  simp only [slice,amp,ite_eq_right hx,smul_eq_mul,map_mul,Complex.conj_ofReal]
  change s * f (insert x Y) * (s * conj (g (insert x Y))) = _
  rw [mul_mul_mul_comm,h,one_mul]

lemma factor_square (m : ℕ) : factor m * conj (factor m) = ((m:ℂ)+1)⁻¹ := by
  unfold factor
  rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    ← sq, Real.sq_sqrt (by positivity)]
  simp

/-- The signed subset embedding preserves all sesquilinear forms
weighted by a function of a sum of single-site observables. Only the
first amplitude needs to have fixed particle number. -/
theorem weighted_pair (hs : ∀ z x, sg z x * sg z x = 1)
    (hf : FixedSize j f) (g : Finset V → ℂ) (t : V → ℝ) (w : ℝ → ℂ) :
    (∑ z : Fin j → V, ordered sg j f z * conj (ordered sg j g z) * w (∑ i, t (z i))) =
      ∑ X : Finset V, f X * conj (g X) * w (∑ x ∈ X, t x) := by
  induction j generalizing f g w with
  | zero =>
    rw [Finset.sum_eq_single_of_mem (∅ : Finset V) (Finset.mem_univ _)]
    · simp [ordered]
    intro X _ hx
    simp [hf X (by simpa using hx)]
  | succ m ih =>
    let P (X : Finset V) := f X * conj (g X) * w (∑ x ∈ X, t x)
    let a := ((m:ℂ)+1)⁻¹
    have step (x : V) :
        (∑ z : Fin m → V, ordered sg (m+1) f (Fin.cons x z) *
          conj (ordered sg (m+1) g (Fin.cons x z)) * w (∑ i, t ((Fin.cons x z : Fin (m+1) → V) i))) =
        a * ∑ Y : Finset V, if x ∈ Y then 0 else P (insert x Y) := by
      calc
        _ = a * ∑ z : Fin m → V, ordered sg m (slice sg f x) z *
            conj (ordered sg m (slice sg g x) z) * w (t x + ∑ i, t (z i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [ordered_cons,ordered_cons,map_mul,mul_mul_mul_comm (factor m),factor_square,
            Fin.sum_univ_succ]
          simp only [Fin.cons_zero,Fin.cons_succ,a,mul_assoc]
        _ = _ := by
          rw [ih (hf.slice x) (slice sg g x) (fun r => w (t x + r))]
          congr 1
          refine Finset.sum_congr rfl fun Y _ => ?_
          by_cases hx : x ∈ Y
          · simp [slice,amp,hx]
          · rw [slice_pair hs x Y hx,ite_eq_right hx]
            simp only [P,Finset.sum_insert hx]
    rw [← Equiv.sum_comp (consEquiv V m)
      (fun z => ordered sg (m+1) f z * conj (ordered sg (m+1) g z) * w (∑ i, t (z i))),
      Fintype.sum_prod_type]
    change (∑ x : V, ∑ z : Fin m → V, ordered sg (m+1) f (Fin.cons x z) *
      conj (ordered sg (m+1) g (Fin.cons x z)) * w (∑ i, t ((Fin.cons x z : Fin (m+1) → V) i))) = ∑ X, P X
    simp_rw [step]
    rw [← Finset.mul_sum,sum_over_insertions,Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hx : X.card = m+1
    · rw [hx,Nat.cast_add,Nat.cast_one]
      exact inv_mul_cancel_left₀ (by exact_mod_cast (Nat.succ_ne_zero m) : (m:ℂ)+1 ≠ 0) _
    · simp [P,hf X hx]

theorem ordered_inner (hs : ∀ z x, sg z x * sg z x = 1) (hf : FixedSize j f)
    (g : Finset V → ℂ) :
    ⟪state sg j g, state sg j f⟫_ℂ = ∑ X, f X * conj (g X) := by
  rw [PiLp.inner_apply]
  simpa only [state,PiLp.toLp_apply,RCLike.inner_apply,mul_one] using
    weighted_pair hs hf g (fun _ => 0) (fun _ => 1)

theorem state_unit (h : Normal sg j f) : ‖state sg j f‖ = 1 := by
  have he := ordered_inner h.sign (show FixedSize j f from h.holes) f
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at he
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,h.unit] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [one_pow]; exact Complex.ofReal_injective he)

end RoundDrop.Positions.CAR
