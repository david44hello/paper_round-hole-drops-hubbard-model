-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Proofs
public import RoundDrop.FlatLimit
import all HubbardFerro.Hubbard.Section44

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
variable {d : Dim}

/-- An actual non-null set at the prescribed volume with finite perimeter.
This uses no geometric inputs. -/
theorem reference_profile (d : Dim) : Profile d (referenceBall d) := by
  have hd : 0 < (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
  have ht := div_pos hd (OptimalBalls.unitRadius_pos (d := d.toNat) (by cases d <;> decide))
  have ha := ht.trans_le (Flat.positive_area d)
  refine ⟨measurableSet_ball,?_,?_⟩
  · have h := reference_volume (rhoStarConst_pos d)
    rw [← h,measureReal_def]
    exact (ENNReal.ofReal_toReal (show volume (referenceBall d) ≠ ⊤ from measure_ball_ne_top)).symm
  · intro h
    rw [area,h,ENNReal.toReal_top,zero_mul] at ha
    exact lt_irrefl _ ha

/-- Simultaneous realizability of the side, repulsion, electron count,
energy and volume requirements of both models, at any positive tolerance. -/
theorem lattice_witness (d : Dim) (C R₀ : ℝ) (j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ s : Sample, R₀ ≤ s.R d ∧ spanScale d C j * s.R d ≤ s.L ∧
      j ≤ torusSites d s.L ∧ (torusSites d s.L : ℝ) ≤ ε * s.U ^ 2 / s.R d ^ 2 ∧
      ∃ ρ τ : Operators d s, IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ ∧
        Ground .hubbard d j s τ := by
  obtain ⟨s,hr,hl,hj,hv⟩ := sample_exists d C R₀ j ε he
  have hcard : Fintype.card (Sites d s) = torusSites d s.L := by
    unfold Sites Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hw := HubbardFerro.Hubbard.exists_unit_projected_sector (V := Sites d s)
    (n := torusSites d s.L - j) (by rw [hcard]; exact Nat.sub_le _ _)
  have ht : ∃ ρ, IsTJGround d s.L s.U j ρ :=
    HubbardFerro.Hubbard.exists_groundState _ _ hw
  obtain ⟨ρ,h₁,h₂,h₃,h₄⟩ := ht
  obtain ⟨v,hv',hn⟩ := hw
  have hh : ∃ τ, Ground .hubbard d j s τ := by
    obtain ⟨τ,hτ⟩ := HubbardFerro.Hubbard.exists_groundState
      (hubbardOp (torusGraph d.toNat s.L) s.U)
      (electronSector (Sites d s × Fin 2) (torusSites d s.L-j)) ⟨v,hv'.2,hn⟩
    exact ⟨τ,hj,hτ⟩
  obtain ⟨τ,hτ⟩ := hh
  refine ⟨s,hr,hl,hj,hv,ρ,τ,⟨h₁,h₂,h₃,?_⟩,hτ⟩
  exact h₄.le.trans (le_add_of_nonneg_right (div_nonneg he.le (sq_nonneg _)))

/-- The lattice conclusions produce nonempty families for every sufficiently
large particle count. Both events hold on the same lattice. -/
theorem joint_example (d : Dim) (iso : Isoperimetry d) (bv : PerimeterFacts d)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C : ℝ, SizeConstant d C ∧ ∀ᶠ j : ℕ in atTop,
      ∃ (s : Sample) (ρ τ : Operators d s), spanScale d C j * s.R d ≤ s.L ∧
        1 - ζ ≤ ballProbability d s j ζ ρ ∧ 1 - ζ ≤ ballProbability d s j ζ τ ∧
        Ground .hubbard d j s τ := by
  obtain ⟨⟨C,hC⟩,h⟩ := theorem_1_2 d iso bv
  refine ⟨C,hC,?_⟩
  filter_upwards [h C hC ζ hζ] with j hj
  obtain ⟨R,ε,_,he,ht,hh⟩ := hj
  obtain ⟨s,hr,hl,hj,hv,ρ,τ,hρ,hτ⟩ := lattice_witness d C R j ε he
  exact ⟨s,ρ,τ,hl,ht s hr hl hj ρ hρ,hh s hr hl hv τ hτ,hτ⟩

end RoundDrop
