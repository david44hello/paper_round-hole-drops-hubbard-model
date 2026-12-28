-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open scoped InnerProductSpace
open Module

abbrev Coeff (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j k : ℕ}

def synth (u : Fin j → E) : Coeff j →ₗ[ℂ] E where
  toFun c := ∑ i, c i • u i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z c := by simp [Finset.smul_sum, smul_smul]

def coeff (u : Fin j → E) : E →ₗ[ℂ] Coeff j where
  toFun x := WithLp.toLp 2 (fun i => ⟪u i, x⟫_ℂ)
  map_add' x y := by ext i; simp
  map_smul' z x := by ext i; simp

lemma synth_inner {u : Fin j → E} (hu : Orthonormal ℂ u) (a b : Coeff j) :
    ⟪synth u a, synth u b⟫_ℂ = ⟪a,b⟫_ℂ := by
  change ⟪∑ i, a i • u i, ∑ i, b i • u i⟫_ℂ = _
  rw [hu.inner_sum, PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm]

lemma synth_norm {u : Fin j → E} (hu : Orthonormal ℂ u) (a : Coeff j) :
    ‖synth u a‖ = ‖a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, synth_inner hu, ← norm_eq_sqrt_re_inner]

lemma remainder_orthogonal {u : Fin j → E} (hu : Orthonormal ℂ u) (x : E) (i : Fin j) :
    ⟪u i, x - synth u (coeff u x)⟫_ℂ = 0 := by
  rw [inner_sub_right]
  exact sub_eq_zero.mpr (hu.inner_right_fintype (fun r => ⟪u r,x⟫_ℂ) i).symm

lemma append_ortho {u : Fin j → E} {v : Fin k → E}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) (h : ∀ i l, ⟪u i,v l⟫_ℂ = 0) :
    Orthonormal ℂ (Fin.append u v) := by
  rw [orthonormal_iff_ite]
  intro i l
  have hn (i : Fin j) (l : Fin k) : Fin.castAdd k i ≠ Fin.natAdd j l := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  cases i using Fin.addCases <;> cases l using Fin.addCases
  · simp [orthonormal_iff_ite.mp hu]
  · simp [h, hn]
  · rw [← inner_conj_symm]
    simp [h, fun i l => (hn i l).symm]
  · simp [orthonormal_iff_ite.mp hv]

/-- An orthonormal family in the range, with actual preimages. -/
lemma range_frame (L : Coeff k →ₗ[ℂ] E) (hL : Function.Injective L) :
    ∃ c : Fin k → Coeff k, Orthonormal ℂ (fun i => L (c i)) := by
  have hr : finrank ℂ (LinearMap.range L) = k := by
    rw [LinearMap.finrank_range_of_inj hL, finrank_euclideanSpace_fin]
  let b := (stdOrthonormalBasis ℂ (LinearMap.range L)).reindex (finCongr hr)
  choose c hc using fun i => (b i).property
  refine ⟨c, ?_⟩
  simp_rw [hc]
  exact b.orthonormal.comp_linearIsometry (LinearMap.range L).subtypeₗᵢ

lemma injective_of_lower (L : Coeff k →ₗ[ℂ] E) {r : ℝ} (hr : 0 < r)
    (h : ∀ c, r * ‖c‖ ≤ ‖L c‖) : Function.Injective L := by
  intro x y he
  have ht := h (x-y)
  rw [map_sub, he, sub_self, norm_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right ht hr))

/-- Complete a prescribed block of occupied directions and retain the
kinetic trace on the complementary block. -/
lemma complement_frame [CompleteSpace E] (T : Coeff j →ₗ[ℂ] E)
    {v : Fin k → Coeff j} (hv : Orthonormal ℂ v) (hk : k ≤ j) :
    ∃ w : Fin (j-k) → Coeff j, Orthonormal ℂ w ∧
      (∑ i, ‖T (v i)‖^2) + (∑ i, ‖T (w i)‖^2) =
      ∑ i, ‖T (EuclideanSpace.single i 1)‖^2 := by
  classical
  let s := Set.range (Sum.inl : Fin k → Fin k ⊕ Fin (j-k))
  let f : Fin k ⊕ Fin (j-k) → Coeff j := Sum.elim v (fun _ => 0)
  have hs : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,i,rfl⟩ ⟨_,l,rfl⟩
    simp [Set.domRestrict, f, orthonormal_iff_ite.mp hv, Subtype.ext_iff]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Nat.add_sub_of_le hk]) hs
  have he (i : Fin k) : b (.inl i) = v i := hb _ ⟨i,rfl⟩
  refine ⟨fun i => b (.inr i), b.orthonormal.comp _ Sum.inr_injective, ?_⟩
  let A := T.toContinuousLinearMap
  let M := A.adjoint.toLinearMap.comp T
  have h (x : Coeff j) : ⟪x, M x⟫_ℂ = (‖T x‖^2 : ℝ) := by
    change ⟪x,A.adjoint (A x)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    rfl
  have ht := (LinearMap.trace_eq_sum_inner M b).symm.trans
    (LinearMap.trace_eq_sum_inner M (EuclideanSpace.basisFun (Fin j) ℂ))
  rw [Fintype.sum_sum_type] at ht
  simp only [he, h, EuclideanSpace.basisFun_apply, ← Complex.ofReal_sum,
    ← Complex.ofReal_add, Complex.ofReal_inj] at ht
  exact ht

lemma synth_single (u : Fin j → E) (i : Fin j) :
    synth u (EuclideanSpace.single i 1) = u i := by
  simp [synth]

/-- The entire window is controlled by the difference between the
added and the removed traces. No extremal eigenvectors are needed. -/
lemma near_level {e : ℕ → ℝ} (he : Monotone e) {κ δ : ℝ} (hδ : 0 ≤ δ)
    (hk : 1 ≤ k) (hj : k ≤ j)
    (lo : (∑ i ∈ Finset.range (j-k), e i) + k * (κ-δ) ≤ ∑ i ∈ Finset.range j, e i)
    (hi : (∑ i ∈ Finset.range (j+k), e i) ≤ (∑ i ∈ Finset.range j, e i) + k * (κ+δ))
    {n : ℕ} (hn : j-k ≤ n) (hn' : n < j+k) :
    |e n - κ| ≤ 2 * k * δ := by
  let l (i : ℕ) := e (j-k+i)
  let u (i : ℕ) := e (j+i)
  have hl : (k:ℝ) * (κ-δ) ≤ ∑ i ∈ Finset.range k, l i := by
    have h := Finset.sum_range_add e (j-k) k
    rw [Nat.sub_add_cancel hj] at h
    rw [h] at lo
    exact le_of_add_le_add_left lo
  have hu : (∑ i ∈ Finset.range k, u i) ≤ k * (κ+δ) := by
    rw [Finset.sum_range_add] at hi
    exact le_of_add_le_add_left hi
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hm (a b : ℕ) (ha : a ∈ Finset.range k) : l a ≤ u b :=
    he (by have := Finset.mem_range.mp ha; omega)
  have hub (a : ℕ) (ha : a ∈ Finset.range k) : l a ≤ κ+δ := by
    apply le_of_mul_le_mul_left _ hk'
    refine le_trans ?_ hu
    simpa using (Finset.sum_le_sum (s := Finset.range k) fun b _ => hm a b ha)
  have hlb (b : ℕ) : κ-δ ≤ u b := by
    apply le_of_mul_le_mul_left _ hk'
    refine hl.trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.range k) fun a ha => hm a b ha)
  have h₁ := Finset.single_le_sum (f := fun i => κ+δ-l i)
    (fun a ha => sub_nonneg.mpr (hub a ha)) (Finset.mem_range.mpr (show 0 < k from hk))
  have h₂ := Finset.single_le_sum (f := fun i => u i-(κ-δ))
    (fun b _ => sub_nonneg.mpr (hlb b)) (Finset.mem_range.mpr (show k-1 < k by omega))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁ h₂
  have ha : l 0 ≤ e n := he (by omega)
  have hb : e n ≤ u (k-1) := he (by omega)
  rw [abs_le]
  constructor <;> linarith

end RoundDrop.SpectralWindow
