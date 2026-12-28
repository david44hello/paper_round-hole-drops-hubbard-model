-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ContinuumCARBasic

@[expose] public section
noncomputable section
namespace RoundDrop.Fermions.Continuum

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X} [SigmaFinite μ] {n : ℕ}

/-! For an antisymmetric state the alternating insertion has a Gram matrix
given by the single-sector canonical anticommutation relation. -/

lemma swap_cross (a b c d : Fin n) (f : Wave μ H n) :
    swapOp a b (swapOp c d f) =
      swapOp (Equiv.swap a b c) (Equiv.swap a b d) (swapOp a b f) := by
  let σ := Equiv.swap a b
  apply Lp.ext
  filter_upwards [swap_ae a b (swapOp c d f),
    (swap_mp μ a b).quasiMeasurePreserving.ae (swap_ae c d f),
    swap_ae (σ c) (σ d) (swapOp a b f),
    (swap_mp μ (σ c) (σ d)).quasiMeasurePreserving.ae (swap_ae a b f)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  congr 1
  funext j
  simp only [Function.comp_apply, σ, Function.Injective.swap_apply (Equiv.swap a b).injective]

lemma swap_tail (a b : Fin n) (u : Lp ℂ 2 μ) (f : Wave μ H n) :
    swapOp a.succ b.succ (tensor u f) = tensor u (swapOp a b f) := by
  apply Lp.ext
  have ht : ∀ᵐ x ∂product μ (n+1),
      swapOp a b f (fun k => x k.succ) = f ((fun k => x k.succ) ∘ Equiv.swap a b) :=
    (split_mp μ n).quasiMeasurePreserving.snd.ae (swap_ae a b f)
  filter_upwards [swap_ae a.succ b.succ (tensor u f),
    (swap_mp μ a.succ b.succ).quasiMeasurePreserving.ae (tensor_ae u f),
    tensor_ae u (swapOp a b f), ht] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero a))
    (Ne.symm (Fin.succ_ne_zero b)), Function.Injective.swap_apply (Fin.succ_injective n)]
  rfl

lemma tensor_tail {f : Wave μ H (n+1)} (hf : Antisymmetric μ f) (u : Lp ℂ 2 μ)
    {a b : Fin (n+1)} (hab : a ≠ b) :
    swapOp a.succ b.succ (tensor u f) = -tensor u f := by
  rw [swap_tail, anti_swap hf hab]
  apply Lp.ext
  have ht : ∀ᵐ x ∂product μ (n+2), (-f : Wave μ H (n+1)) (fun k => x k.succ) =
      -f (fun k => x k.succ) :=
    (split_mp μ (n+1)).quasiMeasurePreserving.snd.ae (Lp.coeFn_neg f)
  filter_upwards [tensor_ae u (-f), Lp.coeFn_neg (tensor u f), tensor_ae u f, ht]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.neg_apply, h3, h4, smul_neg]

/-- Alternating insertion without the inverse square root normalization. -/
def wedge (u : Lp ℂ 2 μ) (f : Wave μ H n) : Wave μ H (n+1) :=
  tensor u f - ∑ i : Fin n, swapOp 0 i.succ (tensor u f)

lemma swap_wedge {f : Wave μ H (n+1)} (hf : Antisymmetric μ f) (u : Lp ℂ 2 μ)
    (i : Fin (n+1)) : swapOp 0 i.succ (wedge u f) = -wedge u f := by
  let T := tensor u f
  let s := Finset.univ.erase i
  have he : swapOp 0 i.succ (∑ k ∈ s, swapOp 0 k.succ T) =
      -(∑ k ∈ s, swapOp 0 k.succ T) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki := (Finset.mem_erase.mp hk).1
    have h := swap_cross 0 k.succ k.succ i.succ T
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (show i.succ ≠ k.succ by simpa using hki.symm)] at h
    rw [← h, tensor_tail hf u hki, map_neg]
  unfold wedge
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), map_sub, map_add, swap_sq, he]
  abel

variable [CompleteSpace H]

lemma exchange_eq {f g : Wave μ H (n+1)} (hf : Antisymmetric μ f)
    (hg : Antisymmetric μ g) (u v : Lp ℂ 2 μ) (i : Fin (n+1)) :
    ⟪tensor u f, swapOp 0 i.succ (tensor v g)⟫_ℂ =
      ⟪contract v f, contract u g⟫_ℂ := by
  by_cases hi : i = 0
  · subst i
    exact exchange _ _ _ _
  have h := (swapOp i.succ (Fin.succ (0 : Fin (n+1)))).inner_map_map
    (tensor u f) (swapOp 0 i.succ (tensor v g))
  rw [tensor_tail hf u hi, swap_cross, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero i))
      (Ne.symm (Fin.succ_ne_zero _)), tensor_tail hg v hi, map_neg, inner_neg_left,
    inner_neg_right, neg_neg, exchange] at h
  exact h.symm

/-- Polarized canonical anticommutation identity for two states in the same sector. -/
theorem wedge_inner {f g : Wave μ H (n+1)} (hf : Antisymmetric μ f)
    (hg : Antisymmetric μ g) (u v : Lp ℂ 2 μ) :
    ⟪wedge u f, wedge v g⟫_ℂ =
      (n+2 : ℂ) * (⟪u,v⟫_ℂ * ⟪f,g⟫_ℂ - (n+1 : ℂ) * ⟪contract v f, contract u g⟫_ℂ) := by
  have h : ⟪tensor u f, wedge v g⟫_ℂ =
      ⟪u,v⟫_ℂ * ⟪f,g⟫_ℂ - (n+1 : ℂ) * ⟪contract v f, contract u g⟫_ℂ := by
    rw [wedge, inner_sub_right, tensor_inner, inner_sum]
    simp [exchange_eq hf hg]
  rw [← h, wedge, inner_sub_left, sum_inner]
  simp only [swap_inner, swap_wedge hg, inner_neg_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem wedge_sq {f : Wave μ H (n+1)} (hf : Antisymmetric μ f) (u : Lp ℂ 2 μ) :
    ‖wedge u f‖ ^ 2 =
      (n+2 : ℝ) * (‖u‖ ^ 2 * ‖f‖ ^ 2 - (n+1 : ℝ) * ‖contract u f‖ ^ 2) := by
  have h := wedge_inner hf hf u u
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  exact_mod_cast h

end RoundDrop.Fermions.Continuum
