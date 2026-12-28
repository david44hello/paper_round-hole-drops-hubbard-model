-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Positivity
public import OptimalBalls.VLower

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open OptimalBalls (translate vExc volume_translate)
namespace Orbitals
variable {d : Dim} {u : Orbitals d} {A : Set (Space d)}

lemma IsState.shift_bound (h : u.IsState) (hm : MeasurableSet A) (he : A =ᵐ[volume] u.occupied)
    (z : Space d) :
    volume.real (symmDiff A (translate A z)) ≤ ∫ x, ‖u.magnet (x+z) - u.magnet x‖^2 := by
  let D := symmDiff A (translate A z)
  have hd : MeasurableSet D :=
    hm.symmDiff ((measurable_id.sub_const z) hm)
  have hν := measurePreserving_add_right (volume : Measure (Space d)) z
  have hi := ((h.magnet_bound.comp_measurePreserving hν).sub h.magnet_bound).integrable_norm_pow
    (p := 2) (by decide)
  have ha : ∀ᵐ x ∂volume, (x ∈ A → ‖u.magnet x‖ = 1) ∧ (x ∉ A → u.magnet x = 0) := by
    filter_upwards [he,h.unit] with x hx hu
    have he' : x ∈ A ↔ x ∈ u.occupied := Iff.of_eq hx
    simp only [he',magnet]
    exact ⟨fun hp => by rw [Set.indicator_of_mem hp,hu hp],fun hp => Set.indicator_of_notMem hp _⟩
  have hv : volume.real D = ∫ x, D.indicator (fun _ => (1:ℝ)) (x+z) := by
    rw [hν.integral_comp (Homeomorph.addRight z).measurableEmbedding, integral_indicator hd,
      setIntegral_const,smul_eq_mul,mul_one]
  rw [show symmDiff A (translate A z) = D from rfl,hv]
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => Set.indicator_nonneg
    (fun _ _ => zero_le_one) (x+z)) hi
  filter_upwards [ha,hν.quasiMeasurePreserving.ae ha] with x hx hz
  change D.indicator (fun _ => (1:ℝ)) (x+z) ≤ ‖u.magnet (x+z) - u.magnet x‖^2
  by_cases hp : x+z ∈ D
  · rw [Set.indicator_of_mem hp]
    simp only [D,Set.mem_symmDiff,OptimalBalls.translate,Set.mem_ofPred_eq,add_sub_cancel_right] at hp
    rcases hp with ⟨hp,hq⟩|⟨hp,hq⟩
    · simp [hx.2 hq,hz.1 hp]
    · simp [hz.2 hq,hx.1 hp]
  rw [Set.indicator_of_notMem hp]
  exact sq_nonneg _

theorem IsState.translation_cost (h : u.IsState) (hm : MeasurableSet A)
    (he : A =ᵐ[volume] u.occupied) :
    vExc A ≤ ∫ x, u.D₃ x := by
  let B := Metric.closedBall (0:Space d) 1
  let ν := (volume : Measure (Space d)).restrict B
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have h1 := h.magnet_bound.comp_fst ν
  have h2 := h1.comp_measurePreserving (measurePreserving_add_prod volume ν)
  have hi : Integrable (Function.uncurry
      (fun x z : Space d => ‖u.magnet (x+z) - u.magnet x‖^2)) (volume.prod ν) :=
    (h2.sub h1).integrable_norm_pow (p := 2) (by decide)
  have hs : B ⊆ {z : Space d | ∀ i, |z i| ≤ 1} := by
    intro z hz i
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le z i).trans (by simpa [B,Metric.mem_closedBall] using hz)
  have hg : ∀ x, (∫ z in B, ‖u.magnet (x+z) - u.magnet x‖^2) ≤ u.D₃ x := by
    intro x
    let Q := {z : Space d | ∀ i, |z i| ≤ 1}
    have hb : Q ⊆ Metric.closedBall (0:Space d) (Real.sqrt d.toNat) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _),
        EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _i : Fin d.toNat, (1:ℝ) := Finset.sum_le_sum fun i _ =>
          by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (hz i) (n := 2)
        _ = _ := by simp
    have ht : IsFiniteMeasure (volume.restrict Q) :=
      isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hb))
    have hp := h.magnet_bound.comp_measurePreserving (measurePreserving_add_left volume x)
    have hc : MemLp (fun _ => u.magnet x) 2 (volume.restrict Q) := memLp_const _
    have hv := ((hp.restrict Q).sub hc).integrable_norm_pow (p := 2) (by decide)
    exact setIntegral_mono_set hv (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs)
  refine le_trans (b := ∫ z in B, ∫ x, ‖u.magnet (x+z) - u.magnet x‖^2)
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
      hi.integral_prod_right (Eventually.of_forall (h.shift_bound hm he))) ?_
  rw [← integral_integral_swap hi]
  exact integral_mono hi.integral_prod_left h.translate_integrable hg

end Orbitals

end RoundDrop
