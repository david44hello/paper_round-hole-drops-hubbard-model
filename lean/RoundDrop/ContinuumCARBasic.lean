-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Fluctuation

@[expose] public section
noncomputable section
namespace RoundDrop.Fermions.Continuum

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X} [SigmaFinite μ] {n : ℕ}

/-! The first-coordinate tensor and contraction on the actual product measure. -/

abbrev Wave (μ : Measure X) [SigmaFinite μ] (H : Type) [NormedAddCommGroup H] (n : ℕ) :=
  Lp H 2 (product μ n)

scoped instance sigmaProduct (μ : Measure X) [SigmaFinite μ] (n : ℕ) : SigmaFinite (product μ n) := by
  unfold product
  infer_instance

omit [InnerProductSpace ℂ H] in
lemma sq_int {Y : Type} [MeasurableSpace Y] {ν : Measure Y} (f : Lp H 2 ν) :
    Integrable (fun x => ‖f x‖ ^ 2) ν :=
  (Lp.memLp f).norm.integrable_sq

lemma int_sq {Y : Type} [MeasurableSpace Y] {ν : Measure Y} (f : Lp H 2 ν) :
    (∫ x, ‖f x‖ ^ 2 ∂ν) = ‖f‖ ^ 2 := by
  have h := integral_re (L2.integrable_inner (𝕜 := ℂ) f f)
  rw [← L2.inner_def] at h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re] using h

def split (X : Type) [MeasurableSpace X] (n : ℕ) :
    (Fin (n+1) → X) ≃ᵐ X × (Fin n → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => X) 0

lemma split_apply (x : Fin (n+1) → X) :
    split X n x = (x 0, fun i => x i.succ) := rfl

lemma join_apply (p : X × (Fin n → X)) :
    (split X n).symm p = Fin.cons p.1 p.2 := by
  apply (split X n).injective
  rw [MeasurableEquiv.apply_symm_apply, split_apply]
  simp

lemma split_mp (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (split X n) (product μ (n+1)) (μ.prod (product μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ => μ) 0

lemma join_mp (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (split X n).symm (μ.prod (product μ n)) (product μ (n+1)) :=
  (split_mp μ n).symm

lemma swap_mp (μ : Measure X) [SigmaFinite μ] (a b : Fin n) :
    MeasurePreserving (fun x : Fin n → X => x ∘ Equiv.swap a b)
      (product μ n) (product μ n) := by
  have he : (fun x : Fin n → X => x ∘ Equiv.swap a b) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => X) (Equiv.swap a b)) := by
    funext x i
    obtain ⟨j,rfl⟩ := (Equiv.swap a b).surjective i
    rw [Function.comp_apply, Equiv.swap_apply_self, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [he]
  exact measurePreserving_piCongrLeft (fun _ => μ) _

def swapOp (a b : Fin n) : Wave μ H n →ₗᵢ[ℂ] Wave μ H n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (swap_mp μ a b)

lemma swap_ae (a b : Fin n) (f : Wave μ H n) :
    ∀ᵐ x ∂product μ n, swapOp a b f x = f (x ∘ Equiv.swap a b) :=
  Lp.coeFn_compMeasurePreserving f (swap_mp μ a b)

lemma swap_sq (a b : Fin n) (f : Wave μ H n) : swapOp a b (swapOp a b f) = f := by
  apply Lp.ext
  filter_upwards [swap_ae a b (swapOp a b f),
    (swap_mp μ a b).quasiMeasurePreserving.ae (swap_ae a b f)] with x h h'
  rw [h, h']
  congr 1
  ext i
  simp

lemma swap_inner (a b : Fin n) (f g : Wave μ H n) :
    ⟪swapOp a b f, g⟫_ℂ = ⟪f, swapOp a b g⟫_ℂ := by
  have h := (swapOp a b).inner_map_map f (swapOp a b g)
  rwa [swap_sq] at h

lemma anti_swap {f : Wave μ H (n+1)} (hf : Antisymmetric μ f)
    {a b : Fin (n+1)} (hab : a ≠ b) : swapOp a b f = -f := by
  apply Lp.ext
  filter_upwards [swap_ae a b f, hf a b hab, Lp.coeFn_neg f] with x hx hy hz
  exact hx.trans (hy.trans hz.symm)

lemma tensor_mem (u : Lp ℂ 2 μ) (f : Wave μ H n) :
    MemLp (fun p : X × (Fin n → X) => u p.1 • f p.2) 2 (μ.prod (product μ n)) := by
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
  · exact (Lp.aestronglyMeasurable u).comp_fst.smul (Lp.aestronglyMeasurable f).comp_snd
  simp only [norm_smul, mul_pow]
  exact (sq_int u).mul_prod (sq_int f)

/-- Insert an orbital as the new first variable. -/
def tensor (u : Lp ℂ 2 μ) (f : Wave μ H n) : Wave μ H (n+1) :=
  ((tensor_mem u f).comp_measurePreserving (split_mp μ n)).toLp _

lemma tensor_ae (u : Lp ℂ 2 μ) (f : Wave μ H n) :
    ∀ᵐ x ∂product μ (n+1), tensor u f x = u (x 0) • f (fun i => x i.succ) :=
  ((tensor_mem u f).comp_measurePreserving (split_mp μ n)).coeFn_toLp

lemma tensor_cons (u : Lp ℂ 2 μ) (f : Wave μ H n) :
    ∀ᵐ p ∂μ.prod (product μ n), tensor u f (Fin.cons p.1 p.2) = u p.1 • f p.2 := by
  filter_upwards [(join_mp μ n).quasiMeasurePreserving.ae (tensor_ae u f)] with p hp
  simpa [join_apply] using hp

lemma inner_cons (f g : Wave μ H (n+1)) :
    ⟪f, g⟫_ℂ = ∫ p : X × (Fin n → X),
      ⟪f (Fin.cons p.1 p.2), g (Fin.cons p.1 p.2)⟫_ℂ ∂μ.prod (product μ n) := by
  rw [L2.inner_def, ← (join_mp μ n).integral_comp']
  simp only [join_apply]

lemma inner_cons_int (f g : Wave μ H (n+1)) :
    Integrable (fun p : X × (Fin n → X) =>
      ⟪f (Fin.cons p.1 p.2), g (Fin.cons p.1 p.2)⟫_ℂ) (μ.prod (product μ n)) := by
  simpa only [Function.comp_def, join_apply] using
    (join_mp μ n).integrable_comp_of_integrable (L2.integrable_inner (𝕜 := ℂ) f g)

lemma tensor_inner (u v : Lp ℂ 2 μ) (f g : Wave μ H n) :
    ⟪tensor u f, tensor v g⟫_ℂ = ⟪u,v⟫_ℂ * ⟪f,g⟫_ℂ := by
  rw [inner_cons, L2.inner_def u, L2.inner_def f, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensor_cons u f, tensor_cons v g] with p hp hq
  rw [hp, hq, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

omit [InnerProductSpace ℂ H] in
lemma cons_mem (f : Wave μ H (n+1)) :
    MemLp (fun p : X × (Fin n → X) => f (Fin.cons p.1 p.2)) 2 (μ.prod (product μ n)) := by
  simpa only [Function.comp_def, join_apply] using (Lp.memLp f).comp_measurePreserving (join_mp μ n)

omit [InnerProductSpace ℂ H] in
lemma slice_mem (f : Wave μ H (n+1)) :
    ∀ᵐ y ∂product μ n, MemLp (fun z => f (Fin.cons z y)) 2 μ := by
  have hf := cons_mem f
  filter_upwards [hf.aestronglyMeasurable.prodMk_right, hf.norm.integrable_sq.prod_left_ae] with y hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

lemma slice_int (u : Lp ℂ 2 μ) (f : Wave μ H (n+1)) :
    ∀ᵐ y ∂product μ n, Integrable (fun z => star (u z) • f (Fin.cons z y)) μ := by
  filter_upwards [slice_mem f] with y hy
  exact memLp_one_iff_integrable.mp ((Lp.memLp u).star.smul hy)

omit [SigmaFinite μ] in
lemma slice_bound (u : Lp ℂ 2 μ) {g : X → H} (hg : MemLp g 2 μ) :
    ‖∫ z, star (u z) • g z ∂μ‖ ^ 2 ≤ ‖u‖ ^ 2 * ∫ z, ‖g z‖ ^ 2 ∂μ := by
  have hc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (f := fun z => ‖u z‖) (g := fun z => ‖g z‖) (μ := μ)
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa using (Lp.memLp u).norm) (by simpa using hg.norm)
  norm_num [← Real.sqrt_eq_rpow, Real.rpow_two, int_sq] at h
  have h' := norm_integral_le_integral_norm (μ := μ) (fun z => star (u z) • g z)
  simp only [norm_smul, norm_star] at h'
  refine (pow_le_pow_left₀ (norm_nonneg _) (h'.trans h) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

lemma contract_mem (u : Lp ℂ 2 μ) (f : Wave μ H (n+1)) :
    MemLp (fun y => ∫ z, star (u z) • f (Fin.cons z y) ∂μ) 2 (product μ n) := by
  have hm : AEStronglyMeasurable (fun p : X × (Fin n → X) =>
      star (u p.1) • f (Fin.cons p.1 p.2)) (μ.prod (product μ n)) :=
    (Lp.memLp u).star.aestronglyMeasurable.comp_fst.smul (cons_mem f).aestronglyMeasurable
  have hs : AEStronglyMeasurable (fun y => ∫ z, star (u z) • f (Fin.cons z y) ∂μ)
      (product μ n) := hm.prod_swap.integral_prod_right'
  refine (memLp_two_iff_integrable_sq_norm hs).mpr ?_
  refine ((cons_mem f).norm.integrable_sq.integral_prod_right.const_mul (‖u‖ ^ 2)).mono'
    (hs.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [slice_mem f] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact slice_bound u hy

/-- Unscaled first-coordinate contraction, with the conjugation of `inside`. -/
def contract (u : Lp ℂ 2 μ) (f : Wave μ H (n+1)) : Wave μ H n :=
  (contract_mem u f).toLp _

lemma contract_ae (u : Lp ℂ 2 μ) (f : Wave μ H (n+1)) :
    ∀ᵐ y ∂product μ n, contract u f y = ∫ z, star (u z) • f (Fin.cons z y) ∂μ :=
  (contract_mem u f).coeFn_toLp

variable [CompleteSpace H]

lemma tensor_contract (u : Lp ℂ 2 μ) (f : Wave μ H n) (g : Wave μ H (n+1)) :
    ⟪tensor u f, g⟫_ℂ = ⟪f, contract u g⟫_ℂ := by
  rw [inner_cons, integral_prod_symm _ (inner_cons_int _ _), L2.inner_def]
  have ht := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (tensor_cons u f)
  apply integral_congr_ae
  filter_upwards [contract_ae u g, slice_int u g, Measure.ae_ae_of_ae_prod ht] with y hy hi he
  rw [hy, ← integral_inner hi]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  change tensor u f (Fin.cons z y) = u z • f y at hz
  rw [hz, inner_smul_left, inner_smul_right]
  rfl

lemma contract_tensor (u : Lp ℂ 2 μ) (f : Wave μ H (n+1)) (g : Wave μ H n) :
    ⟪f, tensor u g⟫_ℂ = ⟪contract u f, g⟫_ℂ := by
  rw [← inner_conj_symm, tensor_contract, inner_conj_symm]

omit [MeasurableSpace X] in
lemma swap_cons (z : X) (x : Fin (n+1) → X) :
    (Fin.cons z x : Fin (n+2) → X) ∘ Equiv.swap 0 (Fin.succ (0 : Fin (n+1))) =
      Fin.cons (x 0) (Fin.cons z (fun i => x i.succ)) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    (show k.succ.succ ≠ (0 : Fin (n+1)).succ from fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h)),
    Fin.cons_succ]

/-- The exchange integral factors through two contractions. -/
lemma exchange (u v : Lp ℂ 2 μ) (f g : Wave μ H (n+1)) :
    ⟪tensor u f, swapOp 0 (Fin.succ (0 : Fin (n+1))) (tensor v g)⟫_ℂ =
      ⟪contract v f, contract u g⟫_ℂ := by
  let i := Fin.succ (0 : Fin (n+1))
  have ha : ∀ᵐ p ∂μ.prod (product μ (n+1)),
      swapOp 0 i (tensor v g) (Fin.cons p.1 p.2) =
        v (p.2 0) • g (Fin.cons p.1 (fun k => p.2 k.succ)) := by
    have h1 := (join_mp μ (n+1)).quasiMeasurePreserving.ae (swap_ae 0 i (tensor v g))
    have h2 := (join_mp μ (n+1)).quasiMeasurePreserving.ae
      ((swap_mp μ 0 i).quasiMeasurePreserving.ae (tensor_ae v g))
    filter_upwards [h1, h2] with p hp hq
    rw [join_apply] at hp hq
    rw [hp, hq]
    simp only [i, swap_cons, Fin.cons_zero, Fin.cons_succ]
  rw [← contract_tensor, inner_cons, integral_prod_symm _ (inner_cons_int _ _), L2.inner_def]
  have ht := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (tensor_cons u f)
  have hv := Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha
  have he : ∀ᵐ x ∂product μ (n+1), contract u g (fun k => x k.succ) =
      ∫ z, star (u z) • g (Fin.cons z (fun k => x k.succ)) ∂μ :=
    (split_mp μ n).quasiMeasurePreserving.snd.ae (contract_ae u g)
  have hi : ∀ᵐ x ∂product μ (n+1),
      Integrable (fun z => star (u z) • g (Fin.cons z (fun k => x k.succ))) μ :=
    (split_mp μ n).quasiMeasurePreserving.snd.ae (slice_int u g)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ht, Measure.ae_ae_of_ae_prod hv, tensor_ae v (contract u g), he, hi]
    with x hx hy hz hw hI
  rw [hz, hw, inner_smul_right, ← integral_inner hI, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx, hy] with z h1 h2
  change tensor u f (Fin.cons z x) = u z • f x at h1
  change swapOp 0 i (tensor v g) (Fin.cons z x) =
    v (x 0) • g (Fin.cons z (fun k => x k.succ)) at h2
  rw [h1, h2, inner_smul_left, inner_smul_right, inner_smul_right, mul_left_comm]
  rfl

end RoundDrop.Fermions.Continuum
