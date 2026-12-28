-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Spectrum
public import HubbardRegion.Closed.Lemma

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho

variable {d : Dim} {j m : ℕ} {F : Tuple d j} {G : Tuple d m}

def fibreMap (F : Tuple d j) (x : Space d) : Spinor →ₗ[ℂ] Spinor where
  toFun := project F x
  map_add' u v := by simp [project, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c u := by
    simp only [project, inner_smul_right, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

/-- An orthonormal family in the form domain selected by F. -/
structure Frame (F : Tuple d j) (G : Tuple d m) : Prop where
  sob : SobolevTuple (whole d) G
  orth : gram (whole d) G = 1
  fixed : ∀ᵐ x ∂volume, ∀ i, project F x (G.value i x) = G.value i x

lemma fixed_self (h : RankOne (whole d) G) :
    ∀ᵐ x ∂volume, ∀ i, project G x (G.value i x) = G.value i x := by
  filter_upwards [h] with x hx i
  by_cases hg : x ∈ phase G
  · obtain ⟨w,hw⟩ := hx
    obtain ⟨u,hu,hl⟩ := line_unit hg hw
    obtain ⟨z,hz⟩ := hl i
    rw [projected_unit hg hu hl, hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  simp [zero_off_phase G hg, project]

lemma Frame.phase_le (h : Frame F G) : phase G ≤ᵐ[volume] phase F := by
  filter_upwards [h.fixed] with x hx hg
  by_contra hf
  have hz (i : Fin m) : G.value i x = 0 := by
    rw [← hx i]
    simp [project, zero_off_phase F hf]
  simp [phase, density, hz] at hg

lemma Frame.fibres (h : Frame F G) (hf : RankOne (whole d) F) :
    RankOne (whole d) G ∧ (∀ᵐ x ∂volume, x ∈ phase G → project G x = project F x) := by
  suffices he : ∀ᵐ x ∂volume, (∃ u, LineAt G x u) ∧
      (x ∈ phase G → project G x = project F x) from
    ⟨he.mono fun _ hx => hx.1, he.mono fun _ hx => hx.2⟩
  filter_upwards [h.fixed, h.phase_le, hf] with x hx hs hr
  by_cases hg : x ∈ phase G
  · obtain ⟨w,hw⟩ := hr
    obtain ⟨u,hu,hl⟩ := line_unit (hs hg) hw
    have hline : LineAt G x u := by
      intro i
      exact ⟨⟪u, G.value i x⟫_ℂ, (hx i).symm.trans (projected_unit (hs hg) hu hl _)⟩
    exact ⟨⟨u,hline⟩,fun _ => funext fun v =>
      (projected_unit hg hu hline v).trans (projected_unit (hs hg) hu hl v).symm⟩
  exact ⟨⟨0, fun i => ⟨0, by simp [zero_off_phase G hg]⟩⟩, fun hp => (hg hp).elim⟩

lemma Frame.mem (h : Frame F G) (hf : Competitor (whole d) F) :
    kinetic (whole d) G ∈ energiesOn F m := by
  obtain ⟨hr,hp⟩ := h.fibres hf.1.2.2
  exact ⟨G, ⟨⟨h.sob,h.orth,hr⟩, ne_top_of_le_ne_top hf.2.1 (measure_mono_ae h.phase_le),
    (integrable_cost h.sob).integrableOn⟩, h.phase_le, hp, rfl⟩

lemma frame_of_mem {q : ℝ} (hq : q ∈ energiesOn F m) :
    ∃ G : Tuple d m, Frame F G ∧ kinetic (whole d) G = q := by
  obtain ⟨G,hg,_,hp,rfl⟩ := hq
  refine ⟨G, ⟨hg.1.1, hg.1.2.1, ?_⟩, rfl⟩
  filter_upwards [hp, fixed_self hg.1.2.2] with x hx he i
  by_cases H : x ∈ phase G
  · rw [← hx H, he i]
  simp [zero_off_phase G H, project]

/-- One summand of the fixed quadratic form, integrated on all of space. -/
def orbitalCost (F : Tuple d j) (g : Fin d.toNat → Space d → Spinor) :=
  ∫ x, ∑ a, Closure.Q F x (g a x)

/-- The varying-phase kinetic integral agrees with the trace of the fixed
form. This uses vanishing of weak derivatives almost everywhere on zero sets. -/
lemma Frame.trace (h : Frame F G) (hf : Admissible (whole d) F) :
    kinetic (whole d) G = ∑ i, orbitalCost F (G.grad i) := by
  have hs : Closure.Square volume F :=
    ⟨fun i => (hf.1 i).1, fun i a => ((hf.1 i).2 a).1⟩
  have hv : Closure.Vanish volume G := Closure.vanish_of_components (D := whole d)
    (fun i a => Closure.chart_zero Closure.chart_whole (h.sob i).1 ((h.sob i).2 a).1
      (Closure.interior_zero isOpen_univ (Closure.lift_interior Closure.chart_whole h.sob) i a))
  have hi (i : Fin m) : Integrable (fun x => ∑ a, Closure.Q F x (G.grad i a x)) volume :=
    integrable_finsetSum _ (fun a _ => hs.integrableQ ((h.sob i).2 a).1)
  have hp := (h.fibres hf.2.2).2
  change (∫ x in phase G, kineticDensity G x) = _
  unfold orbitalCost
  have hm : NullMeasurableSet (phase G) volume := phase_nullMeasurable h.sob
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_indicator₀ hm]
  apply integral_congr_ae
  filter_upwards [hp, hv] with x hx hz
  by_cases hg : x ∈ phase G
  · rw [Set.indicator_of_mem hg]
    simp only [kineticDensity, hx hg, Closure.Q]
  rw [Set.indicator_of_notMem hg]
  simp [Closure.Q, hz hg, project]

end Variational
end RoundDrop
