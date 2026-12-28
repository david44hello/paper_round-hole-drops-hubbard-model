-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesCore
public import RoundDrop.Tail

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set SpinFrame
open scoped FourierTransform

variable {d : Dim} {c : Layer d}

/-- The cut-off sea consumes at most the square of its local amplitude. -/
lemma sea_le {p : Direction} (hp : ‖p‖ = 1) (v : Wave d) : seaForm p v ≤ ‖v‖^2 := by
  let w : Wave d := 𝓕 v
  have he : ‖v‖^2 = (∫ x, ‖w x‖^2) := by
    rw [← wave_norm (v := w) (by rfl),show ‖w‖ = ‖v‖ from Lp.norm_fourier_eq v]
  rw [he]
  let D := {x : Space d | OptimalBalls.kin x < kappaConst d}
  have hi := (Lp.memLp w).integrable_norm_pow (p := 2) (by decide)
  refine le_trans ?_ (setIntegral_le_integral (s := D) hi
    (Eventually.of_forall fun x => sq_nonneg _))
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hi.integrableOn ?_
  exact Eventually.of_forall fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (pauliProject_norm_le hp (w x)) 2

/-- The common spin and the local dominance inequality give a positive
contraction before choosing its spectral expansion. -/
theorem contraction (h : c.Valid) (v : Wave d) :
    c.gammaForm v (h.cut v) ∈ Icc (0:ℝ) (‖v‖^2) := by
  constructor
  · exact add_nonneg (tsum_nonneg fun i => mul_nonneg (h.state.weights i).1 (sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨_,hl⟩ := h.lip
  have hi := allowance_int h.state h.unit hl.continuous h.range (Lp.memLp v)
  have hw := (h.cut v).integrable_norm_pow (p := 2) (by decide)
  refine (add_le_add (h.bound _ (Lp.memLp v))
    (sea_le h.unit ((h.cut v).toLp _))).trans ?_
  rw [wave_norm (h.cut v).coeFn_toLp,wave_norm (v := v) (by rfl)]
  change (∫ x, allowance c v x) + _ ≤ _
  rw [← integral_add hi hw]
  refine integral_mono_ae (hi.add hw)
    ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide)) ?_
  filter_upwards [h.state.pythagoras] with x hx
  have hp : ‖c.P x (v x)‖^2 ≤ ‖v x‖^2 := by
    rw [layer_projection]
    split
    · exact pow_le_pow_left₀ (norm_nonneg _) (pauliProject_norm_le h.unit _) 2
    · exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hx (v x)).le
  have hn := sub_nonneg.mpr (pow_le_one₀ (h.range x).1 (h.range x).2 (n := 2))
  change allowance c v x + ‖c.ψ x • v x‖^2 ≤ _
  rw [allowance,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linarith [mul_le_mul_of_nonneg_left hp hn]

end Faces
end RoundDrop
