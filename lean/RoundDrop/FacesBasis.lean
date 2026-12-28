-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesDiagonal
public import RoundDrop.SpliceBasis

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set
open scoped Classical

variable {d : Dim} {ι : Type} {A : Set (Space d)} (B : HilbertBasis ι ℂ (Wave d))

include B in
lemma countable_basis : Countable ι := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact Splice.countable_ortho B.orthonormal

lemma parseval (v : Wave d) : HasSum (fun i => ‖⟪v,B i⟫_ℂ‖^2) (‖v‖^2) := by
  simpa only [norm_inner_symm v] using Splice.basis_sq B v

def localTest (A : Set (Space d)) (w : Wave d) : Space d → Spinor := A.indicator w

lemma localTest_mem (hA : MeasurableSet A) (w : Wave d) : MemLp (localTest A w) 2 volume :=
  (Lp.memLp w).indicator hA.nullMeasurableSet

lemma local_parseval (hA : MeasurableSet A) {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    HasSum (fun i => ‖∫ x, ⟪f x, localTest A (B i) x⟫_ℂ‖^2) (∫ x in A, ‖f x‖^2) := by
  have hm := hf.indicator hA.nullMeasurableSet
  let w := hm.toLp (A.indicator f)
  have he (i) : (∫ x, ⟪f x, localTest A (B i) x⟫_ℂ) = ⟪w,B i⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    by_cases h : x ∈ A <;> simp [w,hx,localTest,h]
  have hv : ‖w‖^2 = ∫ x in A, ‖f x‖^2 := by
    rw [wave_norm hm.coeFn_toLp,← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ A <;> simp [h]
  simp_rw [he,← hv]
  exact parseval B w

/-- A local trace formula independent of any spin or line constraint. -/
lemma basis_trace (u : Orbitals d) (hu : ∀ i, 0 ≤ u.ν i)
    (hf : ∀ i, MemLp (u.G i) 2 volume)
    (hg : ∀ i, 0 < u.ν i → (∫ x, ⟪u.G i x,u.G i x⟫_ℂ) = 1)
    (hs : Summable u.ν) (hA : MeasurableSet A) :
    IntegrableOn u.rho A volume ∧
      HasSum (fun i => u.gammaForm (localTest A (B i))) (∫ x in A, u.rho x) := by
  let g (k : ℕ) (x : Space d) := u.ν k * ‖u.G k x‖^2
  let a (k : ℕ) := u.ν k * ∫ x in A, ‖u.G k x‖^2
  have hg' (k) : Integrable (g k) volume :=
    ((hf k).integrable_norm_pow (p := 2) (by decide)).const_mul _
  have hn (k x) : 0 ≤ g k x := mul_nonneg (hu k) (sq_nonneg _)
  have ha (k) : (∫ x, A.indicator (g k) x) = a k := by
    rw [integral_indicator hA,show g k = fun x => u.ν k * ‖u.G k x‖^2 from rfl,integral_const_mul]
  have hm : Summable a := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hu k)
      (integral_nonneg fun _ => sq_nonneg _)) (fun k => ?_) hs
    rw [← ha,integral_indicator hA]
    refine (setIntegral_le_integral (hg' k) (Eventually.of_forall (hn k))).trans_eq ?_
    rcases (hu k).eq_or_lt with hz|hp
    · simp [g,← hz]
    have h := integral_re (Ortho.pairing (hf k) (hf k))
    rw [hg k hp] at h
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re, Complex.one_re] at h
    unfold g
    rw [integral_const_mul,h,mul_one]
  have hpos := Orbitals.positive_series (F := fun k => A.indicator (g k))
    (fun k _ => indicator_nonneg (fun x _ => hn k x) _)
    (fun k => (hg' k).indicator hA) (by simp_rw [ha]; exact hm)
  have he : (fun x => ∑' k, A.indicator (g k) x) = A.indicator u.rho := by
    funext x
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]; rfl
    simp [hx]
  rw [he,integrable_indicator_iff hA,integral_indicator hA] at hpos
  simp_rw [ha] at hpos
  let F (p : ℕ × ι) := u.ν p.1 * ‖∫ x, ⟪u.G p.1 x,localTest A (B p.2) x⟫_ℂ‖^2
  have hrow (k) : HasSum (fun i => F (k,i)) (a k) :=
    (local_parseval B hA (hf k)).mul_left _
  have hF : Summable F := (summable_prod_of_nonneg (f := F) (fun p =>
    mul_nonneg (hu p.1) (sq_nonneg _))).mpr ⟨fun k => (hrow k).summable,by
      exact hm.congr (fun k => (hrow k).tsum_eq.symm)⟩
  have hsw : Summable (fun p : ι × ℕ => F p.swap) := hF.comp_injective Prod.swap_injective
  have htot : (∑' p, F p) = ∫ x in A, u.rho x := by
    rw [hF.tsum_prod,hpos.2]
    exact tsum_congr fun k => (hrow k).tsum_eq
  have heq : (∑' i, ∑' k, F (k,i)) = ∫ x in A, u.rho x := by
    exact hsw.tsum_prod.symm.trans (((Equiv.prodComm ι ℕ).tsum_eq F).trans htot)
  refine ⟨hpos.1,?_⟩
  rw [← heq]
  exact hsw.prod.hasSum

end Faces
end RoundDrop
