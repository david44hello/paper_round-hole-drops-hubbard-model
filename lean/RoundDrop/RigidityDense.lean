-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityRow

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals
open HubbardSurface.Sec1
open scoped InnerProductSpace

variable {d : Dim}

abbrev seaBand (d : Dim) := band d (kappaConst d)

lemma low_mem (d : Dim) : MemLp (fun ξ : Space d => (low ξ : ℂ)) 2 volume := by
  have hc : Continuous (fun ξ : Space d => (low ξ : ℂ)) := by unfold low OptimalBalls.kin; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simp only [low,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (le_max_right _ _)]
  exact low_int d

def L (d : Dim) : Scalar d := (low_mem d).toLp _

lemma low_ae (d : Dim) : ⇑(L d) =ᵐ[volume] fun ξ => (low ξ : ℂ) :=
  (low_mem d).coeFn_toLp

lemma low_l1 (d : Dim) : Integrable (fun ξ : Space d => (low ξ : ℂ)) volume := by
  have : IsFiniteMeasure (volume.restrict (seaBand d)) :=
    isFiniteMeasure_restrict.mpr (band_finite (kappaConst_pos d))
  refine ((integrable_indicator_iff (band_measurable d _)).mpr
    (((low_mem d).restrict (seaBand d)).integrable one_le_two)).congr ?_
  filter_upwards with ξ
  by_cases h : ξ ∈ seaBand d
  · exact Set.indicator_of_mem h _
  rw [Set.indicator_of_notMem h,low,max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
  simp

lemma low_pos {ξ : Space d} (hx : ξ ∈ seaBand d) : 0 < low ξ :=
  Real.sqrt_pos.mpr ((sub_pos.mpr hx).trans_le (le_max_left _ _))

/-- Orthogonality to every translate of the low kernel forces vanishing
in the entire open Fermi ball, with no division near its boundary. -/
lemma zero_on_band {f : Scalar d} (h : ∀ x, ⟪f,modulate x (L d)⟫_ℂ = 0) :
    ∀ᵐ ξ ∂volume, ξ ∈ seaBand d → f ξ = 0 := by
  let g := fun ξ => (low ξ : ℂ) * conj (f ξ)
  have hg : Integrable g volume :=
    memLp_one_iff_integrable.mp ((low_mem d).mul (Lp.memLp f).star)
  have hg2 : MemLp g 2 volume := by
    have hc : Continuous (fun ξ : Space d => (low ξ : ℂ)) := by unfold low OptimalBalls.kin; fun_prop
    refine ((Lp.memLp f).norm.const_mul (Real.sqrt (kappaConst d))).mono'
      (hc.aestronglyMeasurable.mul (Lp.memLp f).star.aestronglyMeasurable) ?_
    filter_upwards with ξ
    simp only [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,low,abs_of_nonneg (Real.sqrt_nonneg _),
      RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (max_le (sub_le_self _ (sq_nonneg _)) (kappaConst_pos d).le)) (norm_nonneg _)
  have hzero (x : Space d) : 𝓕 g x = 0 := by
    rw [← h x, L2.inner_def, Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards [mod_ae x (L d),low_ae d] with ξ hx he
    rw [hx,he,real_inner_comm x ξ]
    simp only [g,tone,smul_eq_mul,RCLike.inner_apply,mul_assoc]
  have ht : 𝓕 (hg2.toLp g) = (0 : Scalar d) := by
    apply Lp.ext
    filter_upwards [Plancherel.forward_ae hg hg2,Lp.coeFn_zero (E := ℂ) (p := 2)
      (μ := (volume : Measure (Space d)))] with ξ hξ hz
    rw [hξ,hzero,hz]
    rfl
  have hz : hg2.toLp g = 0 := (Lp.fourierTransformₗᵢ (Space d) ℂ).injective
    (ht.trans (map_zero _).symm)
  have hga := hg2.coeFn_toLp
  rw [hz] at hga
  filter_upwards [hga,Lp.coeFn_zero (E := ℂ) (p := 2)
    (μ := (volume : Measure (Space d)))] with ξ he h0 hx
  have hgz : g ξ = 0 := he.symm.trans h0
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
    ((mul_eq_zero.mp hgz).resolve_left (Complex.ofReal_ne_zero.mpr (low_pos hx).ne'))

lemma dense_low (V : Submodule ℂ (Scalar d)) (h : ∀ x, modulate x (L d) ∈ V)
    {f : Scalar d} (hf : ∀ᵐ ξ ∂volume, ξ ∉ seaBand d → f ξ = 0) :
    f ∈ V.topologicalClosure := by
  rw [← V.orthogonal_orthogonal_eq_closure]
  intro g hg
  have hz := zero_on_band (f := g) (fun x => (V.mem_orthogonal' g).mp hg _ (h x))
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hz,hf] with ξ hx hy
  by_cases hξ : ξ ∈ seaBand d
  · simp [hx hξ]
  simp [hy hξ]

end Rigidity
end RoundDrop
