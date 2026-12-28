-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Contract
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open SpinFrame
namespace Texture
variable {d : Dim} {p : Patches d}

/-- Plane-wave evaluation of the energy of the same spinors used for
the operator bound. Rademacher gives a common full-measure set for all patches. -/
theorem chosen_energy (h : Valid p) : Energy p (chosen p) (rhoStarConst d) := by
  rintro ψ ⟨K,hK⟩ _ hs
  obtain ⟨M,hM⟩ := h.regular
  have ht : ∀ᵐ x ∂volume, ∀ i, DifferentiableAt ℝ (p.θ i) x := by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨_,hi⟩ := h.lip i
    exact hi.ae_differentiableAt
  filter_upwards [ht, hM.ae_differentiableWithinAt_of_mem, hK.ae_differentiableAt] with x hx hn hψ
  have hnx (hts : x ∈ tsupport ψ) : DifferentiableAt ℝ p.n x :=
    (hn (hs hts)).differentiableAt (h.domain.mem_nhds (hs hts))
  have hd := density_eq h hs x
  refine ⟨hd, ?_⟩
  have hcalc := slowSea_excess_density_kappaConst_le h.partitionData hs
    (HubbardSurface.Sec1.exchangeDensity_pos d).le x hnx (fun _ => hψ) (fun _ => hx)
  dsimp only [Valid.partitionData] at hcalc
  obtain ⟨hρ, hcalc⟩ := hcalc
  rw [hρ] at hcalc
  rw [hd]
  unfold kinetic
  simp_rw [envelope_eq]
  refine hcalc.trans (mul_le_mul_of_nonneg_left ?_ (HubbardSurface.Sec1.rhoStarConst_pos d).le)
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (ψ x)] : (1/3:ℝ) * ψ x^2 ≤ ψ x^2)
      (gradSq_nonneg p.n x))) le_rfl

theorem slow_sea (d : Dim) : SlowSea d := by
  refine ⟨rhoStarConst d, HubbardSurface.Sec1.rhoStarConst_pos d, fun p h =>
    ⟨chosen p, chosen_aligned h, chosen_contractive h, chosen_energy h⟩⟩

end Texture

end RoundDrop
