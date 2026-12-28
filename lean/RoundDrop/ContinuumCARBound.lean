-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ContinuumCARExchange
public import RoundDrop.ContinuumCARPosition

@[expose] public section
noncomputable section
namespace RoundDrop.Fermions.Continuum

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure X} [SigmaFinite μ] {n : ℕ}

/-! The hole estimate in dual form. The unnormalized wedge contains one
extra factor of the new particle number in each squared norm. -/

variable {e : Fin (n+1) → Lp ℂ 2 μ} {f g : Wave μ H (n+1)}

lemma wedge_mass (he : Orthonormal ℂ e) (hf : Antisymmetric μ f) :
    ∑ i, ‖wedge (e i) f‖ ^ 2 = (n+2 : ℝ) * (n+1 : ℝ) * ‖f - project e f‖ ^ 2 := by
  simp only [wedge_sq hf, he.1, one_pow, one_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    remainder_norm he, project_norm he]
  ring

lemma wedge_mass_le (w : Weight X) (he : Orthonormal ℂ e) (hg : Antisymmetric μ g) :
    ∑ i, ‖wedge (w.act (e i)) g‖ ^ 2 ≤ (n+2 : ℝ) * (n+1 : ℝ) * ‖g‖ ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin (n+1), (n+2 : ℝ) * ‖g‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [wedge_sq hg]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := (w.act_le (e i)).trans_eq (he.1 i)
      exact (sub_le_self _ (by positivity)).trans
        (mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ (norm_nonneg _) h 2))
    _ = _ := by simp; ring

lemma sum_wedge_inner (w : Weight X) (e : Fin (n+1) → Lp ℂ 2 μ)
    (hf : Antisymmetric μ f) (hg : Antisymmetric μ g) :
    (∑ i, ⟪wedge (e i) f, wedge (w.act (e i)) g⟫_ℂ) =
      (n+2 : ℂ) * ((expected μ e w.val : ℂ) * ⟪f,g⟫_ℂ -
        (n+1 : ℂ) * ⟪project e (w.slot 0 f),g⟫_ℂ) := by
  simp only [wedge_inner hf hg, w.act_trace, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, expected, Complex.ofReal_sum, project_pair, w.contract_zero]

lemma sum_wedge_bound (w : Weight X) (he : Orthonormal ℂ e)
    (hf : Antisymmetric μ f) (hg : Antisymmetric μ g) :
    -RCLike.re (∑ i, ⟪wedge (e i) f, wedge (w.act (e i)) g⟫_ℂ) ≤
      (n+2 : ℝ) * (n+1 : ℝ) * ‖f - project e f‖ * ‖g‖ := by
  let a := fun i => wedge (e i) f
  let b := fun i => wedge (w.act (e i)) g
  calc
    _ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [inner_neg_left, map_neg, norm_neg] using re_inner_le_norm (𝕜 := ℂ) (-(a i)) (b i)
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)).trans ?_
      refine (mul_le_mul_of_nonneg_left (wedge_mass_le w he hg)
        (show 0 ≤ ∑ i, ‖a i‖ ^ 2 by positivity)).trans_eq ?_
      dsimp only [a]
      rw [wedge_mass he hf]
      ring

/-- The contribution of the occupied space minus its trace is controlled
by the norm of the unoccupied part of the original state. -/
theorem hole_bound (w : Weight X) (he : Orthonormal ℂ e)
    (hf : Antisymmetric μ f) (hg : Antisymmetric μ g) :
    (n+1 : ℝ) * RCLike.re ⟪g, project e (w.slot 0 f)⟫_ℂ -
        expected μ e w.val * RCLike.re ⟪g,f⟫_ℂ ≤
      (n+1 : ℝ) * ‖f - project e f‖ * ‖g‖ := by
  have h := sum_wedge_bound w he hf hg
  rw [sum_wedge_inner w e hf hg] at h
  rw [inner_re_symm (𝕜 := ℂ) g, inner_re_symm (𝕜 := ℂ) g f]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n+2 by positivity)
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.natCast_re,
    Complex.ofReal_re, Complex.one_re, Complex.re_ofNat, Complex.add_im, Complex.natCast_im,
    Complex.ofReal_im, Complex.one_im, Complex.im_ofNat, add_zero, zero_mul, sub_zero] at h ⊢
  linarith

omit [CompleteSpace H] in
lemma slot_comm (w : Weight X) (i j : Fin n) (ψ : Wave μ H n) :
    w.slot i (w.slot j ψ) = w.slot j (w.slot i ψ) := by
  apply Lp.ext
  filter_upwards [w.slot_ae i (w.slot j ψ), w.slot_ae j (w.slot i ψ), w.slot_ae j ψ,
    w.slot_ae i ψ] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_comm]

lemma tail_pair (w : Weight X) (e : Fin (n+1) → Lp ℂ 2 μ) (f : Wave μ H (n+1)) (i : Fin n) :
    RCLike.re ⟪w.slot i.succ f,w.slot 0 (project e f)⟫_ℂ =
      RCLike.re ⟪w.slot i.succ f,project e (w.slot 0 f)⟫_ℂ := by
  rw [w.slot_inner, slot_comm, ← w.slot_inner, ← project_tail, ← project_inner, inner_re_symm]

omit [CompleteSpace H] in
lemma deviation_pair (w : Weight X) (c : ℝ) (f h : Wave μ H (n+1)) :
    RCLike.re ⟪w.deviation c f, h⟫_ℂ =
      RCLike.re ⟪w.slot 0 f,h⟫_ℂ + (∑ i : Fin n, RCLike.re ⟪w.slot i.succ f,h⟫_ℂ) -
        c * RCLike.re ⟪f,h⟫_ℂ := by
  rw [Weight.deviation, inner_sub_left, sum_inner, inner_smul_left, Fin.sum_univ_succ,
    Complex.conj_ofReal, map_sub, map_add, map_sum]
  simp

/-- Commuting the centered observable past the projected first coordinate
leaves only the term on that coordinate. -/
lemma commutator_bound (w : Weight X) (he : Orthonormal ℂ e) (f : Wave μ H (n+1)) (c : ℝ) :
    RCLike.re ⟪w.deviation c f, w.slot 0 (project e f)⟫_ℂ -
      RCLike.re ⟪w.deviation c f, project e (w.slot 0 f)⟫_ℂ ≤ ‖f‖ ^ 2 := by
  have h0 : RCLike.re ⟪f, w.slot 0 (project e f)⟫_ℂ =
      RCLike.re ⟪f, project e (w.slot 0 f)⟫_ℂ := by
    rw [← w.slot_inner, ← project_inner, inner_re_symm]
  have h1 : RCLike.re ⟪w.slot 0 f, w.slot 0 (project e f)⟫_ℂ ≤ ‖f‖ ^ 2 := by
    rw [sq]
    exact (re_inner_le_norm _ _).trans (mul_le_mul ((w.atSlot 0).act_le f)
      (((w.atSlot 0).act_le _).trans (project_le he f)) (norm_nonneg _) (norm_nonneg _))
  rw [deviation_pair, deviation_pair, h0, project_diag he]
  simp only [tail_pair]
  linarith [sq_nonneg ‖project e (w.slot 0 f)‖]

omit [CompleteSpace H] in
lemma outside_bound (w : Weight X) (e : Fin (n+1) → Lp ℂ 2 μ) (f g : Wave μ H (n+1)) :
    RCLike.re ⟪g, w.slot 0 f⟫_ℂ - RCLike.re ⟪g, w.slot 0 (project e f)⟫_ℂ ≤
      ‖f - project e f‖ * ‖g‖ := by
  rw [← w.slot_inner, ← w.slot_inner, ← map_sub, ← inner_sub_right, mul_comm]
  exact (re_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((w.atSlot 0).act_le g) (norm_nonneg _))

/-- Test the centered multiplication operator against its value on the wave.
The hole and outside estimates each cost one copy of the mixed term, and the
commutator costs at most the particle number times the squared norm. -/
theorem quadratic (w : Weight X) (he : Orthonormal ℂ e) (hf : Antisymmetric μ f) :
    let g := w.deviation (expected μ e w.val) f
    ‖g‖ ^ 2 ≤ 2 * ((n+1 : ℝ) * ‖f - project e f‖) * ‖g‖ + (n+1 : ℝ) * ‖f‖ ^ 2 := by
  intro g
  have hg : Antisymmetric μ g := w.anti_deviation _ hf
  have h1 := hole_bound w he hf hg
  have h2 := mul_le_mul_of_nonneg_left (commutator_bound w he f (expected μ e w.val))
    (show (0 : ℝ) ≤ n+1 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (outside_bound w e f g)
    (show (0 : ℝ) ≤ n+1 by positivity)
  have h4 := w.moment hf (expected μ e w.val)
  dsimp only [g] at *
  linarith only [h1, h2, h3, h4]

lemma outside_sq (he : Orthonormal ℂ e) (hf1 : ‖f‖ = 1) :
    ((n+1 : ℝ) * ‖f - project e f‖) ^ 2 = (n+1 : ℝ) * ((n+1 : ℝ) - inside μ f e) := by
  rw [mul_pow, remainder_norm he, hf1, project_inside he]
  ring

/-- The stronger two-radical estimate for a normalized continuum state. -/
theorem deviation_bound (w : Weight X) (he : Orthonormal ℂ e) (hf : Antisymmetric μ f)
    (hf1 : ‖f‖ = 1) :
    ‖w.deviation (expected μ e w.val) f‖ ≤
      Real.sqrt ((n+1 : ℝ) * ((n+1 : ℝ) - inside μ f e)) +
      Real.sqrt ((n+1 : ℝ) * ((n+1 : ℝ) - inside μ f e + 1)) := by
  have h := quadratic w he hf
  rw [hf1, one_pow, mul_one] at h
  have hs := outside_sq he hf1
  rw [← hs, Real.sqrt_sq (by positivity), ← sub_le_iff_le_add']
  apply Real.le_sqrt_of_sq_le
  linarith only [h, hs]

end RoundDrop.Fermions.Continuum
