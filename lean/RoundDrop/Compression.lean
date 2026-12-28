-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Bulk
public import RoundDrop.Spectrum
public import RoundDrop.ConvexLevels

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j m : ℕ}

def share (d : Dim) := d.toReal / (d.toReal + 2)
def gammaPower (d : Dim) := 1 + 2 / d.toReal

lemma share_pos (d : Dim) : 0 < share d := by
  cases d <;> norm_num [share, Dim.toReal]
lemma share_le (d : Dim) : share d ≤ 1 := by
  cases d <;> norm_num [share, Dim.toReal]
lemma gammaPower_eq (d : Dim) : gammaPower d = (share d)⁻¹ := by
  cases d <;> norm_num [share, gammaPower, Dim.toReal]

theorem tangent (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
      1 + (share d)⁻¹ * (x-1) + c * |x-1| * min 1 |x-1| ≤ x ^ gammaPower d := by
  obtain ⟨c,hc,h⟩ := tangent_gap d.toNat (by cases d <;> decide)
  refine ⟨c,hc,fun x hx => ?_⟩
  have hdim : (d.toNat:ℝ) = d.toReal := by cases d <;> norm_num [Dim.toReal, Dim.toNat]
  rw [← gammaPower_eq]
  simpa only [hdim,gammaPower] using h x hx

lemma power_bound {x : ℝ} (d : Dim) (hx : 0 ≤ x) (hu : x ≤ 2) :
    x ^ gammaPower d ≤ 4 := by
  have hp : 0 ≤ gammaPower d := by cases d <;> norm_num [gammaPower, Dim.toReal]
  have hq : gammaPower d ≤ 2 := by cases d <;> norm_num [gammaPower, Dim.toReal]
  calc
    _ ≤ (2:ℝ) ^ gammaPower d := Real.rpow_le_rpow hx hu hp
    _ ≤ (2:ℝ) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
    _ = 4 := by norm_num

/-- For each variational family, the cost of the occupied region is
the volume share of the minimizing energy. -/
def VolumeShare (d : Dim) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
    priceVolume F = (1-share d)*energyAt d j

/-- Compare the original region with every spatial dilatation of a
subspace in that region. -/
def ScaleInequality (d : Dim) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ G : Tuple d m, Competitor (whole d) G →
    ∀ r : ℝ, 0 < r →
      kappaConst d * m ≤ r^2 * kinetic (whole d) G + priceVolume G / r^d.toReal

def LevelFloor (d : Dim) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ levels ∈ spectra d j, ∀ m : ℕ,
    (kappaConst d * j - (1-share d)*energyAt d j) * ((m:ℝ) / j)^gammaPower d ≤
      ∑ i ∈ Finset.range m, levels i

theorem normalized_gap {e : ℕ → ℝ} (hj : 1 ≤ j) (h : LevelFloor d)
    (he : e ∈ spectra d j)
    (hval : (∑ k ∈ Finset.range j, e k) = share d * energyAt d j)
    (haff : (∑ k ∈ Finset.range m, e k) =
      (∑ k ∈ Finset.range j, e k) + ((m:ℝ) - j) * e (j-1)) :
    (kappaConst d - (1-share d) * (energyAt d j / j)) * ((m:ℝ) / j)^gammaPower d ≤
      share d * (energyAt d j / j) + ((m:ℝ) / j - 1) * e (j-1) := by
  have h0 : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hb := h j hj e he m
  rw [haff,hval] at hb
  apply le_of_mul_le_mul_left _ h0
  convert hb using 1 <;> field_simp <;> ring

end RoundDrop
