-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceSeries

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

/-- A square integrable, continuously indexed family of spinors. -/
abbrev SquareField (μ : Measure Y) (K : Space d → Y → Spinor) :=
  MemLp (Function.uncurry K) 2 (volume.prod μ)

abbrev BandSpace (μ : Measure Y) := Lp ℂ 2 μ

variable (B : Axes (BandSpace μ))

def coefficient (w : BandSpace μ) (k : Y → Spinor) :=
  ∫ y, star (w y) • k y ∂μ

def column (B : Axes (BandSpace μ)) (K : Space d → Y → Spinor) (i : ℕ) (x : Space d) :=
  coefficient (B.vec i) (K x)

lemma star_mem (w : BandSpace μ) : MemLp (fun y => star (w y)) 2 μ := by
  refine (Lp.memLp w).mono (Lp.aestronglyMeasurable w).star ?_
  exact Eventually.of_forall fun y => (norm_star (w y)).le

lemma coeff_int {k : Y → Spinor} (hk : MemLp k 2 μ) (w : BandSpace μ) :
    Integrable (fun y => star (w y) • k y) μ :=
  memLp_one_iff_integrable.mp ((star_mem w).smul hk)

lemma scalar_sum {g : Y → ℂ} (hg : MemLp g 2 μ) :
    HasSum (fun i => ‖∫ y, star (B.vec i y) * g y ∂μ‖^2) (∫ y, ‖g y‖^2 ∂μ) := by
  have he (i) : ⟪B.vec i,hg.toLp g⟫_ℂ = ∫ y, star (B.vec i y) * g y ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with y hy
    rw [hy,RCLike.inner_apply,mul_comm,starRingEnd_apply]
  have hn : ‖hg.toLp g‖^2 = ∫ y, ‖g y‖^2 ∂μ := by
    apply Complex.ofReal_injective
    have hw : ((‖hg.toLp g‖^2 : ℝ) : ℂ) = ⟪hg.toLp g,hg.toLp g⟫_ℂ := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hw, MeasureTheory.L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with y hy
    rw [hy]
    simp [inner_self_eq_norm_sq_to_K]
  simp_rw [← he,← hn]
  exact B.parseval _

lemma spin_sum {k : Y → Spinor} (hk : MemLp k 2 μ) :
    HasSum (fun i => ‖coefficient (B.vec i) k‖^2) (∫ y, ‖k y‖^2 ∂μ) := by
  have hcoord (a : Fin 2) : MemLp (fun y => k y a) 2 μ := by
    simpa only [EuclideanSpace.inner_single_left,map_one,one_mul] using
      hk.const_inner (𝕜 := ℂ) (EuclideanSpace.single a (1:ℂ))
  have he (i : ℕ) (a : Fin 2) : coefficient (B.vec i) k a =
      ∫ y, star (B.vec i y) * k y a ∂μ := by
    have h := integral_inner (𝕜 := ℂ) (coeff_int hk (B.vec i)) (EuclideanSpace.single a (1:ℂ))
    simpa [coefficient,EuclideanSpace.inner_single_left, inner_smul_right] using h.symm
  simp_rw [EuclideanSpace.norm_sq_eq,he]
  rw [integral_finsetSum _ (fun a _ => (hcoord a).integrable_norm_pow (p := 2) (by decide))]
  exact hasSum_sum fun a _ => scalar_sum B (hcoord a)

variable [SFinite μ]

lemma slice (h : SquareField μ K) : ∀ᵐ x ∂volume, MemLp (K x) 2 μ := by
  filter_upwards [h.aestronglyMeasurable.prodMk_left,
    (h.integrable_norm_pow (p := 2) (by decide)).prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

lemma marginal (h : SquareField μ K) :
    Integrable (fun x => ∫ y, ‖K x y‖^2 ∂μ) volume :=
  (h.integrable_norm_pow (p := 2) (by decide)).integral_prod_left

/-- Compress a continuous family onto countably many columns. Parseval
gives a summable spatial energy for those columns. -/
theorem square (h : SquareField μ K) : Square (column B K) := by
  have hi (i) : MemLp (column B K i) 2 volume := by
    have hm : AEStronglyMeasurable (column B K i) volume :=
      (((star_mem (B.vec i)).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).smul h.aestronglyMeasurable).integral_prod_right'
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ((marginal h).mono' (hm.norm.pow _) ?_)
    filter_upwards [slice h] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hs := spin_sum B hx
    exact (hs.summable.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq
  refine ⟨hi,summable_of_sum_le (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (c := ∫ x, ∫ y, ‖K x y‖^2 ∂μ) fun S => ?_⟩
  have hint (i) (_ : i ∈ S) := (hi i).integrable_norm_pow (p := 2) (by decide)
  rw [← integral_finsetSum S hint]
  refine integral_mono_ae (integrable_finsetSum S hint) (marginal h) ?_
  filter_upwards [slice h] with x hx
  have hs := spin_sum B hx
  exact (hs.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq

end Faces.Packets
end RoundDrop
