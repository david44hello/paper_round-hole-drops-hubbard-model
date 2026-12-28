-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Wall
public import RoundDrop.Event
public import HubbardRegion.ScaleExamples
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1

variable {d : Dim}

/-- Volume of the reference ball, with positivity of the Fermi density
discharged using the lattice constants. -/
theorem reference_mass (d : Dim) :
    rhoStarConst d * volume.real (referenceBall d) = 1 := by
  have hp := rhoStarConst_pos d
  rw [reference_volume hp, mul_inv_cancel₀ hp.ne']

theorem ball_mass (d : Dim) (j : ℕ) (hj : 1 ≤ j) (x : Space d) :
    rhoStarConst d * volume.real (dropBall d j x) = j := by
  have hp := rhoStarConst_pos d
  rw [drop_volume hp hj, mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]

/-- The explicit wall competitor bounds the infimum whenever the
prices are bounded below. -/
theorem sigma_upper (hb : BddBelow (cellPrices d)) : sigma d ≤ wallCost d :=
  (csInf_le hb (show (bare d).price 1 ∈ cellPrices d from
    ⟨bare d,1,le_rfl,bare_cell d 1,rfl⟩)).trans (bare_upper (rhoStarConst_pos d) (exchangeDensity_pos d))

theorem tension_from_bounds (hl : CoarseBound d) (hr : Recovery d) : Tension d :=
  tension_of_recovery hl hr (bare_upper (rhoStarConst_pos d) (exchangeDensity_pos d))

/-- All side, hole count and volume conditions of Theorem 1.2 can hold
simultaneously. The construction allows any positive tolerance and any R₀. -/
theorem sample_exists (d : Dim) (C R₀ : ℝ) (j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ s : Sample, R₀ ≤ s.R d ∧ spanScale d C j * s.R d ≤ s.L ∧ j ≤ torusSites d s.L ∧
      (torusSites d s.L : ℝ) ≤ ε * s.U ^ 2 / s.R d ^ 2 := by
  let A := max 1 (spanScale d C j)
  have ha : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  let T := max 1 (max R₀ (A^d.toNat / ε))
  obtain ⟨n,hn⟩ := exists_nat_ge (max (j:ℝ) (T*A))
  let R := (2*(n:ℝ)+4) / A
  have hR : 0 < R := by unfold R; positivity
  let s := latticeAt d n R hR
  have hL : (s.L : ℝ) = 2*(n:ℝ)+4 := by simp [s, latticeAt]
  have hEq : (s.L : ℝ) = A*R := by rw [hL, mul_comm A R]; exact (div_mul_cancel₀ _ ha.ne').symm
  have hT : T ≤ R := by
    unfold R
    exact (le_div_iff₀ ha).mpr (le_trans ((le_max_right _ _).trans hn) (by linarith [(Nat.cast_nonneg (α := ℝ) n)]))
  have h1 : 1 ≤ R := (le_max_left _ _).trans hT
  have hm := (le_max_right _ _).trans hT
  have hh : A^d.toNat ≤ ε*R := (div_le_iff₀' he).mp ((le_max_right _ _).trans hm)
  have hn' : j ≤ n := Nat.cast_le.mp ((le_max_left _ _).trans hn)
  refine ⟨s, ?_⟩
  rw [show s.R d = R from scale_latticeAt d n R hR]
  refine ⟨(le_max_left _ _).trans hm, ?_, ?_, ?_⟩
  · rw [hEq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le
  · apply le_trans _ (Sample.side_le_sites s d)
    change j ≤ 2*n+4
    omega
  · rw [torusSites, Nat.cast_pow, hEq, le_div_iff₀ (by positivity), mul_pow,
      show s.U = 4 * R^(d.toNat+2) from rfl]
    calc
      _ ≤ ε * R * R ^ d.toNat * R ^ 2 := by gcongr
      _ = ε * R ^ (d.toNat + 3) := by ring
      _ ≤ ε * R ^ (2 * (d.toNat + 2)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) he.le
      _ ≤ ε * (4 * R ^ (d.toNat + 2)) ^ 2 := by
        rw [mul_comm 2, pow_mul, mul_pow]
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

end RoundDrop
