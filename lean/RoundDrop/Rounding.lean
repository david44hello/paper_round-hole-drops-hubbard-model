-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Pressure
public import RoundDrop.Recovery
public import RoundDrop.Fractional
public import RoundDrop.ThinCharge

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ} {u : Orbitals d}

def Refill (d : Dim) : Prop :=
  ∀ j m : ℕ, m ≤ j → energyAt d j ≤ energyAt d m + energyAt d (j-m)

/-- Select an integer strictly below the trace. This works for infinite
rank too, and loses at most one particle. -/
lemma round_trace (ht : u.Trial) (hp : 0 < u.trace) (ha : 0 ≤ aCost d) :
    ∃ m : ℕ, (m:ℝ) < u.trace ∧ u.trace ≤ m+1 ∧
      energyAt d m ≤ u.price + kappaConst d * u.trace := by
  let m := ⌈u.trace⌉₊ - 1
  have he : (m:ℝ) + 1 = (⌈u.trace⌉₊:ℝ) := by
    rw [← Nat.cast_succ]
    congr 1
    exact Nat.sub_add_cancel (Nat.ceil_pos.mpr hp)
  have hm : (m:ℝ) < u.trace := by linarith only [he, Nat.ceil_lt_add_one hp.le]
  have hu : u.trace ≤ (m:ℝ)+1 := he.symm ▸ Nat.le_ceil u.trace
  obtain ⟨S,hS,hcard,hcost⟩ := trace_choice u.orbitalCost u.ν ht.state.weights
    u.orbitalCost_nonneg ht.mass ht.total m hm
  refine ⟨m,hm,hu,?_⟩
  have hc := ht.subfamily ha hS
  rw [hcard] at hc
  rw [Orbitals.price, sub_add_cancel]
  exact hc.trans (add_le_add hcost le_rfl)

/-- A fractional trial missing O(j^(1-1/d)) particles suffices. The
subadditive cost of replacing the missing holes has a smaller surface
order. This avoids choosing a distant cube for the last fraction. -/
theorem recovery_of_below (ha : 0 ≤ aCost d) (hk : 0 < kappaConst d)
    (hb : SurfaceOrder d) (hf : Refill d) (ht : BelowTarget d) : Recovery d := by
  obtain ⟨C,hC,hbound⟩ := hb
  intro r hr ε he
  obtain ⟨K,hK,h⟩ := ht r hr (ε/2) (half_pos he)
  have hs := thin_charge (power d) K (C+kappaConst d) (power_pos d) (power_lt d)
    hK.le (by positivity) (ε/2) (half_pos he)
  filter_upwards [h,hs,eventually_ge_atTop 1] with j htrial hsmall hj
  obtain ⟨u,hu,hp,huj,hdef,hprice⟩ := htrial
  obtain ⟨m,hm,hmu,hc⟩ := round_trace hu hp ha
  have hmj : m < j := Nat.cast_lt.mp (hm.trans_le huj)
  have hd : ((j-m : ℕ):ℝ) = (j:ℝ) - m := Nat.cast_sub hmj.le
  have hthin : (C + kappaConst d) * (1 + surfaceScale d (j-m)) ≤ ε/2 * surfaceScale d j := by
    apply hsmall _ (Nat.cast_nonneg _)
    rw [hd]
    change (j:ℝ) - m ≤ K * surfaceScale d j + 1
    linarith only [hmu,hdef]
  have hy : kappaConst d * u.trace ≤ kappaConst d * ((m:ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hmu hk.le
  have hf' := hf j m hmj.le
  have hlast := (hbound (j-m) (by omega)).2
  rw [hd] at hlast
  have hpos := mul_nonneg hk.le (scale_pos d (show 1 ≤ j-m by omega)).le
  rw [normalized, div_le_iff₀ (scale_pos d hj)]
  linarith only [hpos, hC, hlast, hthin, hy, hprice, hf', hc]

theorem recovery_of_faces (ha : 0 ≤ aCost d) (hk : 0 < kappaConst d)
    (hb : SurfaceOrder d) (hf : Refill d) (ht : FaceTrials d) : Recovery d :=
  recovery_of_below ha hk hb hf (below_of_faces ha hb ht)

end RoundDrop
