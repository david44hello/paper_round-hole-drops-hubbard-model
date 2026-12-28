-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesPackets
public import RoundDrop.Tail

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces.Packets
open Set Splice
open scoped Classical

variable {d : Dim} {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
  {K J : Space d → Y → Spinor}

variable [SFinite μ] (B : Axes (BandSpace μ))

omit [SFinite μ] in
lemma tensor {a : Space d → ℝ} {b : Y → ℝ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 μ) :
    MemLp (fun p : Space d × Y => a p.1 * b p.2) 2 (volume.prod μ) := by
  have h1 := ha.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := μ))
  have h2 := hb.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space d))) (ν := μ))
  refine (memLp_two_iff_integrable_sq (h1.mul h2)).mpr ?_
  change Integrable (fun p : Space d × Y => (a p.1 * b p.2)^2) _
  simp only [mul_pow]
  exact ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha).mul_prod
    ((memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mp hb)

lemma swap_integral (h : SquareField μ K) (w : BandSpace μ)
    {g : Space d → ℝ} (hg : MemLp g 2 volume) :
    (∫ x, g x • coefficient w (K x)) =
      ∫ y, star (w y) • (∫ x, g x • K x y) ∂μ := by
  have hi : Integrable (Function.uncurry (fun x y => g x • star (w y) • K x y)) (volume.prod μ) := by
    refine ((tensor hg.norm (star_mem w).norm).integrable_mul h.norm).mono' ?_ ?_
    · exact (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).smul
        (((star_mem w).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).smul h.aestronglyMeasurable)
    · filter_upwards with p
      simp only [Function.uncurry,norm_smul,Pi.mul_apply,mul_assoc,le_refl]
  simp only [coefficient, ← integral_smul]
  rw [integral_integral_swap hi]
  simp_rw [smul_comm (g _) (star _)]

lemma column_weak (h : SquareField μ K) (h' : SquareField μ J)
    {e : Space d} (hw : ∀ᵐ y ∂μ, WeakPartial e (fun x => K x y) (fun x => J x y))
    (i : ℕ) : WeakPartial e (column B K i) (column B J i) := by
  refine ⟨((square B h).mem i).locallyIntegrable one_le_two,
    ((square B h').mem i).locallyIntegrable one_le_two,fun φ hφ hc => ?_⟩
  have hg : MemLp (fun x => fderiv ℝ φ x e) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e))).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ e)
  unfold column
  rw [swap_integral h' _ (hφ.continuous.memLp_of_hasCompactSupport hc),
    swap_integral h _ hg, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw] with y hy
  rw [hy.2.2 φ hφ hc,smul_neg]

lemma col_inner {v : Space d → Spinor} (hv : MemLp v 2 volume)
    (h : SquareField μ K) (i : ℕ) :
    (∫ x, ⟪v x,column B K i x⟫_ℂ) =
      ∫ y, star (B.vec i y) * (∫ x, ⟪v x,K x y⟫_ℂ) ∂μ := by
  have hi : Integrable (Function.uncurry (fun x y =>
      star (B.vec i y) * ⟪v x,K x y⟫_ℂ)) (volume.prod μ) := by
    refine ((tensor hv.norm (star_mem (B.vec i)).norm).integrable_mul h.norm).mono' ?_ ?_
    · exact ((star_mem (B.vec i)).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((hv.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).inner h.aestronglyMeasurable)
    · filter_upwards with p
      simp only [Function.uncurry,norm_mul,Pi.mul_apply]
      rw [mul_comm ‖v _‖,mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [slice h] with x hx
  rw [column,coefficient,← integral_inner (coeff_int hx (B.vec i))]
  simp only [inner_smul_right]

lemma test_mem {v : Space d → Spinor} (hv : MemLp v 2 volume)
    (h : SquareField μ K) :
    MemLp (fun y => ∫ x, ⟪v x,K x y⟫_ℂ) 2 μ := by
  have hm : AEStronglyMeasurable (fun p : Space d × Y => ⟪v p.1,K p.1 p.2⟫_ℂ)
      (volume.prod μ) :=
    (hv.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).inner h.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun y => ∫ x, ⟪v x,K x y⟫_ℂ) μ :=
    hm.prod_swap.integral_prod_right'
  have hi := h.integrable_norm_pow (p := 2) (by decide)
  refine (memLp_two_iff_integrable_sq_norm hm').mpr
    ((hi.integral_prod_right.const_mul (‖hv.toLp v‖^2)).mono' (hm'.norm.pow 2) ?_)
  filter_upwards [hi.prod_left_ae,h.aestronglyMeasurable.prodMk_right] with y hy hmy
  have hk : MemLp (fun x => K x y) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hmy).mpr hy
  have he : (∫ x, ⟪v x,K x y⟫_ℂ) = ⟪hv.toLp v,hk.toLp _⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp,hk.coeFn_toLp] with x hx hx'
    rw [hx,hx']
  rw [Real.norm_of_nonneg (sq_nonneg _), he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq ?_
  rw [mul_pow, wave_norm hk.coeFn_toLp]
  rfl

lemma test_sum {v : Space d → Spinor} (hv : MemLp v 2 volume)
    (h : SquareField μ K) :
    HasSum (fun i => ‖∫ x, ⟪column B K i x,v x⟫_ℂ‖^2)
      (∫ y, ‖∫ x, ⟪K x y,v x⟫_ℂ‖^2 ∂μ) := by
  have hs := scalar_sum B (test_mem hv h)
  simp_rw [← col_inner B hv h] at hs
  have aux (w : Space d → Spinor) : ‖∫ x, ⟪v x,w x⟫_ℂ‖ = ‖∫ x, ⟪w x,v x⟫_ℂ‖ := by
    simp_rw [← inner_conj_symm (w _) (v _),integral_conj,RCLike.norm_conj]
  simp_rw [aux] at hs
  exact hs

end Faces.Packets
end RoundDrop
