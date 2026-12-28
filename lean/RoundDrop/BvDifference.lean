-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationCube
public import RoundDrop.MollifiedIntegral

@[expose] public section
noncomputable section
namespace RoundDrop.VariationCube

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Blowup

variable {d : Dim} {f : Space d → ℝ} {z : Space d}

private def segmentMean (f : Space d → ℝ) (z x : Space d) :=
  ∫ t in (0:ℝ)..1, f (x - t • z)

private lemma smooth_mean (hf : ContDiff ℝ ∞ f) (z : Space d) :
    ContDiff ℝ ∞ (segmentMean f z) := by
  let F (x : Space d) (t : ℝ) := f (x - t • z)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    hf.comp (show ContDiff ℝ ∞ (fun p : Space d × ℝ => p.1 - p.2 • z) by fun_prop)
  unfold segmentMean
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact Mollified.smooth_integral (μ := volume) isCompact_Icc measurableSet_Ioc
    Set.Ioc_subset_Icc_self hF

private lemma mean_bound (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (z x : Space d) :
    ‖segmentMean f z x‖ ≤ 1 := by
  have h (t : ℝ) : ‖f (x - t • z)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hb _).1]
    exact (hb _).2
  simpa [segmentMean] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := fun t => f (x - t • z)) (fun t _ => h t)

private lemma segment_in_box {Q : Window d} {x : Space d} (hx : x ∈ box Q)
    (hy : x + z ∈ box Q) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : x + t • z ∈ box Q := by
  have he : Q.coord (x + t • z) = (1-t) • Q.coord x + t • Q.coord (x + z) := by
    unfold Window.coord
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    module
  intro i
  rw [he, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, abs_lt]
  have hI : Convex ℝ (Set.Ioo (-Q.s) Q.s) := convex_Ioo _ _
  exact hI (abs_lt.mp (hx i)) (abs_lt.mp (hy i))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

/-- The whole swept support is compact and stays inside the open cube. -/
private lemma mean_support {Q : Window d} (hc : HasCompactSupport f)
    (hs : ∀ x ∈ tsupport f, x ∈ box Q ∧ x + z ∈ box Q) :
    HasCompactSupport (segmentMean f z) ∧ tsupport (segmentMean f z) ⊆ box Q := by
  let shift (p : Space d × ℝ) := p.1 + p.2 • z
  let K := shift '' (tsupport f ×ˢ Set.Icc (0:ℝ) 1)
  have hK : IsCompact K :=
    (hc.isCompact.prod isCompact_Icc).image (show Continuous shift by unfold shift; fun_prop)
  have hsub : tsupport (segmentMean f z) ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra h
    apply hx
    rw [segmentMean, intervalIntegral.integral_of_le zero_le_one]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact image_eq_zero_of_notMem_tsupport (fun hy =>
      h ⟨(x - t • z,t), ⟨hy,ht.1.le,ht.2⟩, sub_add_cancel _ _⟩)
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
  rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
  exact segment_in_box (hs x hx).1 (hs x hx).2 ht

/-- Along the line through x the mean is an integral with endpoints s-1 and s.
Differentiating the two endpoints gives the desired finite difference. -/
private lemma mean_direction (hf : Continuous f) (z x : Space d) :
    HasDerivAt (fun s : ℝ => segmentMean f z (x + s • z)) (f x - f (x-z)) 0 := by
  let g (t : ℝ) := f (x + t • z)
  have hg : Continuous g := hf.comp (show Continuous (fun t : ℝ => x + t • z) by fun_prop)
  let G (s : ℝ) := ∫ t in (0:ℝ)..s, g t
  have hG (s : ℝ) : HasDerivAt G (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have he : (fun s : ℝ => segmentMean f z (x + s • z)) = fun s => G s - G (s-1) := by
    funext s
    unfold G
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) g s
    rw [sub_zero] at h
    rw [← h]
    simp only [segmentMean, g, sub_smul, add_sub_assoc]
  have hends : g 0 - g (0-1) = f x - f (x-z) := by simp [g, sub_eq_add_neg]
  rw [he, ← hends]
  exact (hG 0).fun_sub ((hG (0-1)).comp_sub_const 0 1)

/-- The divergence of a scalar multiple of a constant vector is the
directional derivative of the scalar. -/
private lemma div_const (hf : Differentiable ℝ f) (v x : Space d) :
    OptimalBalls.divergence (fun y => f y • v) x = fderiv ℝ f x v := by
  unfold OptimalBalls.divergence OptimalBalls.pd
  rw [((hf x).hasFDerivAt.smul_const v).fderiv]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d.toNat) ℝ).sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, smul_eq_mul,
    mul_comm]
  rfl

private lemma div_mean (hf : ContDiff ℝ ∞ f) (z x : Space d) :
    OptimalBalls.divergence (fun y => segmentMean f z y • (‖z‖⁻¹ • z)) x =
      ‖z‖⁻¹ * (f x - f (x-z)) := by
  have hd := (smooth_mean hf z).differentiable (by simp)
  have hline : HasDerivAt (fun s : ℝ => x + s • z) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x
  have h := (hd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [div_const hd, map_smul, smul_eq_mul, h.unique (mean_direction hf.continuous z x)]

private lemma perimeter_test {E : Set (Space d)} {β : Measure (Space d)}
    (hβ : PerimeterMeasure E β) {Q : Window d} {φ : Space d → Space d}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ box Q)
    (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ x in E, OptimalBalls.divergence φ x) ≤ β.real (box Q) := by
  have ho : IsOpen (box Q) := by
    simp only [box, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by unfold Window.coord; fun_prop) continuous_const
  have : IsFiniteMeasure β := hβ.1
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top β (box Q))).mp
  rw [hβ.2.2 _ ho]
  exact le_iSup (fun ψ : {ψ : Space d → Space d // ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
    tsupport ψ ⊆ box Q ∧ ∀ x, ‖ψ x‖ ≤ 1} =>
      ENNReal.ofReal (∫ x in E, OptimalBalls.divergence ψ.1 x)) ⟨φ,hφ,hc,hs,hb⟩

/-- Test the local perimeter with the mean along the segment times its unit direction. -/
theorem difference (d : Dim) : Difference d := by
  intro E β _ hβ Q _ z f hf hc hb hs
  by_cases hz : z = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  obtain ⟨hc',hs'⟩ := mean_support hc hs
  let v := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  have h := perimeter_test hβ (Q := Q) (φ := fun x => segmentMean f z x • v)
    (((smooth_mean hf z).of_le (by simp)).smul contDiff_const)
    (hc'.smul_right (f' := fun _ => v))
    ((tsupport_smul_subset_left _ (fun _ => v)).trans hs')
    (fun x => by rw [norm_smul, hv, mul_one]; exact mean_bound hb z x)
  unfold v at h
  simp only [div_mean hf, integral_const_mul] at h
  exact (inv_mul_le_iff₀ hp).mp h

end RoundDrop.VariationCube
