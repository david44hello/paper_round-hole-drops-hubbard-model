-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Core

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

def vacuum (d : Dim) : Orbitals d := ⟨0, 0, 0, 0⟩

@[simp] theorem vacuum_rho (d : Dim) (x : Space d) : (vacuum d).rho x = 0 := by
  simp [vacuum, Orbitals.rho]

@[simp] theorem vacuum_occupied (d : Dim) : (vacuum d).occupied = ∅ := by
  ext x
  simp [Orbitals.occupied]

@[simp] theorem vacuum_kinetic (d : Dim) (x : Space d) : (vacuum d).kineticAt x = 0 := by
  simp [Orbitals.kineticAt, vacuum]

@[simp] theorem vacuum_form (d : Dim) (v : Space d → Spinor) : (vacuum d).gammaForm v = 0 := by
  simp [Orbitals.gammaForm, vacuum]

theorem vacuum_state (d : Dim) : (vacuum d).IsState := by
  constructor
  · simp [vacuum]
  · intro i
    refine ⟨MemLp.zero, fun a => ⟨MemLp.zero, ?_⟩⟩
    refine ⟨locallyIntegrable_zero, locallyIntegrable_zero, ?_⟩
    intros
    simp [vacuum]
  · simp [vacuum]
  · rw [show (vacuum d).traceH1 = 0 by funext i; simp [Orbitals.traceH1, vacuum]]
    exact summable_zero
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · rw [show (vacuum d).magnet = 0 by funext x; simp [Orbitals.magnet]]
    exact aestronglyMeasurable_zero
  · simp
  · simp [vacuum]

theorem wall_lip (d : Dim) : LipschitzWith 1 (wall (d := d)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h : |x (firstAxis d) - y (firstAxis d)| ≤ dist x y := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) (firstAxis d)
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  unfold wall
  rw [abs_le] at h ⊢
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

def bare (d : Dim) : Layer d :=
  ⟨vacuum d, EuclideanSpace.single 0 1, wall⟩

theorem wall_range (x : Space d) : wall x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

/-- A genuine semi-infinite sea meeting the empty phase. Its finite core vanishes. -/
theorem bare_cell (d : Dim) (s : ℝ) : (bare d).IsCell s := by
  refine ⟨⟨vacuum_state d, ?_, ⟨1, wall_lip d⟩, wall_range, ?_, ?_⟩,
    ∅, isCompact_empty, Set.empty_subset _, ?_, fun _ _ => rfl⟩
  · simp [bare]
  · simp [bare]
  · intro v _
    rw [show (bare d).core = vacuum d from rfl, vacuum_form]
    apply integral_nonneg
    intro x
    obtain ⟨hn, hu⟩ := wall_range x
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hn hu)) (sq_nonneg _)
  · simp [bare]

theorem bare_occupied (d : Dim) :
    (bare d).occupied = {x : Space d | x (firstAxis d) < 0} := by
  ext x
  simp only [Layer.occupied, bare, vacuum_occupied, Set.empty_union, Set.mem_ofPred_eq, wall]
  rcases lt_or_ge (x (firstAxis d)) 0 with hx|hx
  · exact iff_of_true (ne_of_gt (lt_min zero_lt_one (lt_max_of_lt_left (neg_pos.mpr hx)))) hx
  · simp [max_eq_right (neg_nonpos.mpr hx), not_lt.mpr hx]

theorem bare_nonempty (d : Dim) : (bare d).occupied.Nonempty := by
  rw [bare_occupied]
  exact ⟨EuclideanSpace.single (firstAxis d) (-1), by simp⟩

theorem prices_nonempty (d : Dim) : (cellPrices d).Nonempty :=
  ⟨_, bare d, 1, le_rfl, bare_cell d 1, rfl⟩

end RoundDrop
