-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityPropagation

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim}

lemma pairing_limit {m : ℕ → Space d → ℂ} {b : Space d → ℂ}
    {S : ℕ → Wave d →L[ℂ] Wave d} {T : Wave d →L[ℂ] Wave d}
    (hs : ∀ n, Acts (m n) (S n)) (ht : Acts b T)
    {M : ℝ} (hb : ∀ n ξ, ‖m n ξ‖ ≤ M) (hl : ∀ ξ, Tendsto (fun n => m n ξ) atTop (𝓝 (b ξ)))
    (v e : Wave d) : Tendsto (fun n => ⟪v,S n e⟫_ℂ) atTop (𝓝 ⟪v,T e⟫_ℂ) := by
  have hr (A : Wave d →L[ℂ] Wave d) :
      ⟪v,A e⟫_ℂ = ∫ ξ, ⟪(𝓕 v : Wave d) ξ,(𝓕 (A e) : Wave d) ξ⟫_ℂ := by
    rw [← L2.inner_def,Lp.inner_fourier_eq]
  simp_rw [hr]
  refine tendsto_integral_of_dominated_convergence
    (fun ξ => M * (‖(𝓕 v : Wave d) ξ‖ * ‖(𝓕 e : Wave d) ξ‖))
    (fun n => (L2.integrable_inner _ _).aestronglyMeasurable)
    (((Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm).const_mul _) ?_ ?_
  · intro n
    filter_upwards [hs n e] with ξ hx
    rw [hx,inner_smul_right,norm_mul]
    exact mul_le_mul (hb n ξ) (norm_inner_le_norm _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hb n ξ))
  filter_upwards [ae_all_iff.mpr fun n => hs n e,ht e] with ξ hx he
  simp only [hx,he,inner_smul_right]
  exact (hl ξ).mul_const _

theorem local_limit {m : ℕ → Space d → ℂ} {b : Space d → ℂ} {R M : ℝ}
    (hr : 0 < R) (hm : ∀ n, Measurable (m n)) (hi : ∀ n, Integrable (m n) volume)
    (hs : ∀ n y, R ≤ ‖y‖ → 𝓕⁻ (m n) y = 0) (hb : ∀ n ξ, ‖m n ξ‖ ≤ M)
    (hl : ∀ ξ, Tendsto (fun n => m n ξ) atTop (𝓝 (b ξ))) :
    LocalSymbol b := by
  have hbm : Measurable b := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hl)
  obtain ⟨T,ht⟩ := bounded_action hbm (fun ξ => le_of_tendsto (hl ξ).norm
    (Eventually.of_forall fun n => hb n ξ))
  choose S hS using fun n => bounded_action (hm n) (hb n)
  refine ⟨T,R,hr,ht,fun x w e he => ?_⟩
  let D := Metric.ball x (w+R)
  have hv := (Lp.memLp (T e)).indicator
    (show MeasurableSet Dᶜ from Metric.isOpen_ball.measurableSet.compl).nullMeasurableSet
  let v := hv.toLp _
  have hz (n) : ⟪v,S n e⟫_ℂ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hv.coeFn_toLp,propagation_integrable (hS n) (hi n) (hs n) x w e he]
      with y hy hn
    by_cases h : y ∈ D
    · simp [v,hy,h]
    simp [hn h]
  have hzero := tendsto_nhds_unique (pairing_limit hS ht hb hl v e)
    (tendsto_const_nhds.congr fun n => (hz n).symm)
  have heq : ⟪v,v⟫_ℂ = ⟪v,T e⟫_ℂ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with y hy
    by_cases h : y ∈ D <;> simp [v,hy,h]
  have h0 := inner_self_eq_zero.mp (heq.trans hzero)
  have hve : ⇑v =ᵐ[volume] 0 := h0.symm ▸ Lp.coeFn_zero Spinor 2 volume
  filter_upwards [hv.coeFn_toLp,hve] with y hy hvy hn
  exact (Set.indicator_of_mem (show y ∈ Dᶜ from hn) (⇑(T e))).symm.trans (hy.symm.trans hvy)

end Rigidity
end RoundDrop
