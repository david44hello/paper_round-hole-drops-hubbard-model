-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Subfamily
public import RoundDrop.Bulk
public import RoundDrop.ScaleChoice

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {u : Orbitals d}

/-- The gain of a fractional occupation is bounded by the gain from
completely filling the orbitals whose kinetic energy is below κ. -/
lemma partial_gain (ht : u.Trial) (ha : 0 ≤ aCost d) (h : SurfaceOrder d) (S : Finset ℕ) :
    (∑ i ∈ S, (kappaConst d * u.ν i - u.ν i * u.orbitalCost i)) ≤
      aCost d * volume.real u.occupied := by
  obtain ⟨C,_,h⟩ := h
  let A := S.filter fun i => 0 < u.ν i ∧ u.orbitalCost i < kappaConst d
  have hA : ∀ i ∈ A, 0 < u.ν i := fun i hi => (Finset.mem_filter.mp hi).2.1
  have hg : (∑ i ∈ A, (kappaConst d - u.orbitalCost i)) ≤
      aCost d * volume.real u.occupied := by
    by_cases he : A.Nonempty
    · have hm := (h _ (Finset.card_pos.mpr he)).1.trans (ht.subfamily ha hA)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith only [hm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
      exact mul_nonneg ha measureReal_nonneg
  refine le_trans ?_ hg
  unfold A
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hw,hu⟩ := ht.state.weights i
  split
  · next hi => nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hi.2.le)]
  · next hi =>
    by_cases hp : 0 < u.ν i
    · have hle := le_of_not_gt (fun hlt => hi ⟨hp,hlt⟩)
      nlinarith [mul_le_mul_of_nonneg_left hle hw]
    · rw [le_antisymm (not_lt.mp hp) hw]
      ring_nf
      exact le_rfl

theorem price_nonnegative (ht : u.Trial) (ha : 0 ≤ aCost d) (h : SurfaceOrder d) :
    0 ≤ u.price := by
  have hm := (ht.mass.hasSum.mul_left (kappaConst d)).sub ht.total.hasSum
  have hb := le_of_tendsto hm (Filter.Eventually.of_forall (partial_gain ht ha h))
  unfold Orbitals.price Orbitals.trace
  linarith only [hb]

/-- The packing estimate required from tiling the faces of a polytope.
The scale is continuous and the state need not have integral trace. -/
def FaceTrials (d : Dim) : Prop :=
  ∀ r ∈ cellPrices d, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∃ u : Orbitals d, u.Trial ∧ 0 < u.trace ∧
      |u.trace - L^d.toNat| ≤ C * L^(d.toNat-1) ∧
      u.price ≤ (r * area d + ε) * L^(d.toNat-1)

/-- Bring the mass just below the target. -/
def BelowTarget (d : Dim) : Prop :=
  ∀ r ∈ cellPrices d, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ j : ℕ in atTop, ∃ u : Orbitals d, u.Trial ∧ 0 < u.trace ∧
      u.trace ≤ j ∧ (j:ℝ) - u.trace ≤ K * surfaceScale d j ∧
      u.price ≤ (r * area d + ε) * surfaceScale d j

theorem below_of_faces (ha : 0 ≤ aCost d) (hb : SurfaceOrder d)
    (hf : FaceTrials d) : BelowTarget d := by
  intro r hr ε he
  obtain ⟨C,hC,h⟩ := hf r hr ε he
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp h
  obtain ⟨K,hK,hk⟩ := inward d.toNat (by cases d <;> decide) C hC
  have hdim : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat,Dim.toReal]
  simp_rw [hdim] at hk
  refine ⟨K,hK,?_⟩
  filter_upwards [hk L₀] with j hj
  obtain ⟨L,hL₀,h1,hj',hh⟩ := hj
  obtain ⟨u,ht,hp,hm,hq⟩ := hL L hL₀
  obtain ⟨huj,hju⟩ := hh u.trace hm
  have hLpos : 0 < L := one_pos.trans_le h1
  have hg : 0 ≤ r * area d + ε := nonneg_of_mul_nonneg_left
    ((price_nonnegative ht ha hb).trans hq) (pow_pos hLpos _)
  rw [← stretch_power]
  exact ⟨u,ht,hp,huj,hju,hq.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hLpos.le hj' _) hg)⟩

end RoundDrop
