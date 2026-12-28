-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceRows
public import HubbardRegion.Closed.Lemma
public import HubbardRegion.Gram.Sobolev

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A continuum frame written by its two rows. Coefficients may include
both a countable old state and an L² space over the Fermi ball. -/
structure Frame (d : Dim) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  A : Space d → Row E
  D : Fin d.toNat → Space d → Row E
  n : Space d → Direction

namespace Frame
variable (F : Frame d E)

structure Sobolev : Prop where
  val : MemLp F.A 2 volume
  grad : ∀ a, MemLp (F.D a) 2 volume
  weak : ∀ c : E, H1 (whole d) (fun x => F.A x c) (fun a x => F.D a x c)

def mass (v : E) := ∫ x, ‖F.A x v‖^2
def scale (v : E) : ℂ := ((Real.sqrt (F.mass v))⁻¹ : ℝ)

def spectral (b : Axes E) : Orbitals d where
  ν i := F.mass (b.vec i)
  G i x := F.scale (b.vec i) • F.A x (b.vec i)
  grad i a x := F.scale (b.vec i) • F.D a x (b.vec i)
  spin := F.n

variable {F} {b : Axes E}

omit [CompleteSpace E] in
lemma mass_nn (F : Frame d E) (v : E) : 0 ≤ F.mass v := integral_nonneg fun _ => sq_nonneg _

omit [CompleteSpace E] in
lemma mass_scale {v : E} (hp : 0 < F.mass v) :
    F.mass v * ‖F.scale v‖^2 = 1 := by
  rw [scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),inv_pow,
    Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']

omit [CompleteSpace E] in
lemma scaled (F : Frame d E) (v : E) {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (w : X) (h : F.mass v = 0 → w = 0) :
    F.mass v * ‖F.scale v • w‖^2 = ‖w‖^2 := by
  rcases (F.mass_nn v).eq_or_lt with he|hp
  · simp [h he.symm]
  rw [norm_smul,mul_pow,← mul_assoc,mass_scale hp,one_mul]

omit [CompleteSpace E] in
lemma spectral_h1 (hf : F.Sobolev) (b : Axes E) (i : ℕ) :
    H1 (whole d) ((F.spectral b).G i) ((F.spectral b).grad i) := by
  have h := hf.weak (b.vec i)
  exact ⟨h.1.const_smul (F.scale (b.vec i)),fun a =>
    ⟨((h.2 a).1).const_smul (F.scale (b.vec i)),Ortho.weak_smul (h.2 a).2 (F.scale (b.vec i))⟩⟩

lemma mass_eq (hf : F.Sobolev) (v : E) :
    ⟪v,covariance F.A v⟫_ℂ = (F.mass v : ℂ) := by
  rw [covariance_pair hf.val, mass, ← integral_complex_ofReal]
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow]

lemma spectral_gram (hf : F.Sobolev)
    (he : ∀ i, ∃ z : ℂ, covariance F.A (b.vec i) = z • b.vec i)
    (i k : ℕ) (hi : 0 < (F.spectral b).ν i) (_hk : 0 < (F.spectral b).ν k) :
    (∫ x, ⟪(F.spectral b).G i x,(F.spectral b).G k x⟫_ℂ) =
      if i = k then 1 else 0 := by
  change 0 < F.mass (b.vec i) at hi
  simp only [spectral,inner_smul_left,inner_smul_right,integral_const_mul,
    ← covariance_pair hf.val]
  by_cases h : i = k
  · subst k
    rw [ite_eq_left rfl,mass_eq hf,← mul_assoc,Complex.mul_conj']
    have ht := congrArg Complex.ofReal (mass_scale hi)
    push_cast at ht
    simpa only [mul_comm] using ht
  obtain ⟨z,hz⟩ := he k
  rw [ite_eq_right h,hz,inner_smul_right,b.perp i k h]
  simp

omit [CompleteSpace E] in
lemma vanish (hf : F.Sobolev) (v : E) :
    ∀ᵐ x ∂volume, F.mass v = 0 → F.A x v = 0 ∧ ∀ a, F.D a x v = 0 := by
  by_cases hv : F.mass v = 0
  · have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
      ((row_eval hf.val v).integrable_norm_pow (p := 2) (by decide))).mp hv
    let G : HubbardRegion.Field d (Space d) 1 :=
      ⟨fun _ x => F.A x v,fun _ a x => F.D a x v⟩
    have hg : SobolevTuple (whole d) G := fun _ => hf.weak v
    have hc := Closure.chart_whole (d := d)
    have hh (a) := Closure.chart_zero hc (hg 0).1 ((hg 0).2 a).1
      (Closure.interior_zero hc.1 (Closure.lift_interior hc hg) 0 a)
    filter_upwards [hz,ae_all_iff.mpr hh] with x hx ht _
    have hx' : F.A x v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    exact ⟨hx',fun a => ht a hx'⟩
  exact Eventually.of_forall fun _ h => False.elim (hv h)

lemma trace_summable (hf : F.Sobolev) (b : Axes E) :
    Summable (F.spectral b).traceH1 := by
  have h₁ := square_summable b hf.val
  have h₂ := hasSum_sum (s := Finset.univ) (fun a _ => (square_summable b (hf.grad a)).hasSum)
  refine (h₁.add h₂.summable).congr fun i => ?_
  simp only [Orbitals.traceH1,spectral,mul_add,mul_one,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [vanish hf (b.vec i)] with x hx
  exact (F.scaled _ _ (fun h => (hx h).2 a)).symm

def contractive (F : Frame d E) : Prop :=
  ∀ v : Space d → Spinor, MemLp v 2 volume → ‖response F.A v‖^2 ≤ ∫ x, ‖v x‖^2

lemma mass_le (hf : F.Sobolev) (hc : F.contractive) (b : Axes E) (i : ℕ) :
    F.mass (b.vec i) ≤ 1 := by
  let v := b.vec i
  have hm : ‖response F.A (fun x => F.A x v)‖^2 ≤ F.mass v := hc _ (row_eval hf.val v)
  have he : ⟪v,response F.A (fun x => F.A x v)⟫_ℂ = (F.mass v : ℂ) := by
    rw [response_pair hf.val (row_eval hf.val v),← covariance_pair hf.val,mass_eq hf]
  have hn := norm_inner_le_norm (𝕜 := ℂ) v (response F.A (fun x => F.A x v))
  rw [he,Complex.norm_real,Real.norm_of_nonneg (F.mass_nn v)] at hn
  have ht := hn.trans (mul_le_of_le_one_left (norm_nonneg _) (b.length i))
  change F.mass v ≤ 1
  nlinarith [pow_le_pow_left₀ (F.mass_nn v) ht 2]

end Frame
end RoundDrop.Splice
