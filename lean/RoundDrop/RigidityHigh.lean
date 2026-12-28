-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityTransfer

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {u : Orbitals d}

lemma highMem (h : u.IsState) (i : ℕ) : MemLp (u.weighted high i) 2 volume :=
  h.weighted_mem (by unfold high OptimalBalls.kin; fun_prop) i (h.high_bound i).2.2.2

def hot (h : u.IsState) (i : ℕ) : Wave d :=
  𝓕⁻ ((highMem h i).toLp _)

lemma hot_sq (h : u.IsState) (i : ℕ) (y : Space d) :
    ‖hot h i y‖^2 = u.frequencyDensity high i y := by
  rw [frequencyDensity,dite_eq_left (highMem h i)]
  rfl

lemma high_dominated (h : u.IsState) :
    ∀ᵐ x ∂volume, (∑' i, u.ν i * u.frequencyDensity high i x) ≤ u.defects x := by
  have ha (i) : ∀ᵐ x ∂volume, u.ν i * u.frequencyDensity low i x =
      u.ν i * ‖∫ y, lowKernel (x-y) • u.G i y‖^2 := by
    rcases (h.weights i).1.eq_or_lt with hi|hi
    · simp [← hi]
    exact (h.low_spatial hi).mono fun x hx => by rw [hx]
  filter_upwards [D₁_le h,ae_all_iff.mpr ha] with x hx he
  refine le_trans ?_ hx
  unfold D₁
  refine le_add_of_nonneg_right (sub_nonneg.mpr ?_)
  simp_rw [he]
  exact h.scalar_test _ (low_kernel_test x).1

lemma hot_finite (h : u.IsState) (S : Finset ℕ) (B : Set (Space d)) :
    (∑ i ∈ S, u.ν i * ∫ y in B, ‖hot h i y‖^2) ≤ u.defect B := by
  let g := fun i y => u.ν i * u.frequencyDensity high i y
  have hi (i) : Integrable (g i) volume := (h.high_bound i).1.const_mul _
  have hn (i y) : 0 ≤ g i y := mul_nonneg (h.weights i).1 (u.frequency_nonneg _ _ _)
  have hs : Summable (fun i => ∫ y in B, g i y) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (hn i)) (fun i => ?_) h.energy_high
    have ht := setIntegral_le_integral (hi i) (Eventually.of_forall (hn i)) (s := B)
    exact ht.trans_eq (integral_const_mul _ _)
  have he := integral_tsum_of_summable_integral_norm (μ := volume.restrict B)
    (fun i => (hi i).integrableOn)
    (by simpa only [Real.norm_of_nonneg (hn _ _)] using hs)
  simp_rw [hot_sq,← integral_const_mul]
  refine (hs.sum_le_tsum S (fun i _ => integral_nonneg (hn i))).trans ?_
  rw [he]
  exact integral_mono_of_nonneg (Eventually.of_forall fun y => tsum_nonneg (fun i => hn i y))
    h.defects_integrable.1.integrableOn (ae_restrict_of_ae (high_dominated h))

def Supported (e : Wave d) (x : Space d) (w : ℝ) :=
  ∀ᵐ y ∂volume, y ∉ Metric.ball x w → e y = 0

/-- Approximation of a multiplier by an operator of finite propagation,
with error measured in L² of the symbol. This statement has no states,
defects, spin alignment, or uniformity in a sequence of orbitals. -/
def Approximation (d : Dim) : Prop :=
  ∀ a : Mode d, ∀ ε : ℝ, 0 < ε →
    ∃ (g : Scalar d) (T : Wave d →L[ℂ] Wave d) (R : ℝ), ‖g‖^2 ≤ ε ∧ 0 < R ∧
      (∀ x w e, Supported e x w → Supported (T e) x (w+R)) ∧
      ∀ e : Wave d, ∀ᵐ ξ ∂volume, symbol a ξ • (𝓕 e : Wave d) ξ =
        cut a ξ • (𝓕 e : Wave d) ξ + g ξ • (𝓕 e : Wave d) ξ +
        (high ξ : ℂ) • (𝓕 (T e) : Wave d) ξ

lemma local_bessel {n : ℕ} {x : Space d} {w : ℝ} {e : Fin n → Wave d}
    (ho : Orthonormal ℂ e) (T : Wave d →L[ℂ] Wave d)
    (ht : ∀ i, Supported (T (e i)) x w) (f : Wave d) :
    (∑ i, ‖⟪f,T (e i)⟫_ℂ‖^2) ≤ ‖T.adjoint‖^2 * ∫ y in Metric.ball x w, ‖f y‖^2 := by
  let B := Metric.ball x w
  let g := B.indicator (⇑f)
  have hg : MemLp g 2 volume := (Lp.memLp f).indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
  have he (i) : ⟪f,T (e i)⟫_ℂ = ⟪T.adjoint (hg.toLp g),e i⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht i,hg.coeFn_toLp] with y hy hy'
    by_cases hm : y ∈ B
    · simp [hy',g,hm]
    simp [hy hm]
  simp_rw [he,norm_inner_symm (T.adjoint _)]
  have hn : ‖hg.toLp g‖^2 = ∫ y in B, ‖f y‖^2 := by
    rw [wave_norm hg.coeFn_toLp,← integral_indicator Metric.isOpen_ball.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Metric.ball x w <;> simp [g,B,hy]
  refine (ho.sum_inner_products_le (x := T.adjoint (hg.toLp g)) (s := Finset.univ)).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (T.adjoint.le_opNorm (hg.toLp g)) 2).trans_eq
    (by rw [mul_pow,hn])

theorem hot_trace (h : u.IsState) {n : ℕ} {x : Space d} {w : ℝ} {e : Fin n → Wave d}
    (ho : Orthonormal ℂ e) (T : Wave d →L[ℂ] Wave d)
    (ht : ∀ i, Supported (T (e i)) x w)
    (v : Fin n → Coeff)
    (hv : ∀ i k, v i k = (Real.sqrt (u.ν k) : ℂ) * ⟪hot h k,T (e i)⟫_ℂ) :
    (∑ i, ‖v i‖^2) ≤ ‖T.adjoint‖^2 * u.defect (Metric.ball x w) := by
  have hlim (i) : Tendsto (fun S : Finset ℕ => ∑ k ∈ S, ‖v i k‖^2) atTop (𝓝 (‖v i‖^2)) := by
    rw [coeff_sq]
    have hs : Summable (fun k => ‖v i k‖^2) := by
      simpa using (lp.memℓp (v i)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    exact hs.hasSum
  apply le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => hlim i))
  refine Eventually.of_forall fun S => ?_
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hot_finite h S _) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [hv,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (h.weights k).1,← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (local_bessel ho T ht _) (h.weights k).1

end Rigidity
end RoundDrop
