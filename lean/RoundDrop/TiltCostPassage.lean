-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostSpin

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

/-- A block of bond lengths [s,2s) in lattice units. -/
structure Mesh where
  R : ℕ → ℝ
  s : ℕ → ℕ
  large : ∀ n, 1 ≤ R n
  start : ∀ n, 1 ≤ s n
  grow : Tendsto s atTop atTop
  fine : Tendsto (fun n => (s n:ℝ)/R n) atTop (𝓝 0)

lemma Mesh.pos (g : Mesh) (n : ℕ) : 0 < g.R n := zero_lt_one.trans_le (g.large n)

lemma Mesh.shrinks (g : Mesh) : Tendsto (fun n => (g.R n)⁻¹) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g.fine
    (fun n => (inv_pos.mpr (g.pos n)).le) fun n => ?_
  rw [← one_div]
  exact div_le_div_of_nonneg_right (show (1:ℝ) ≤ g.s n by exact_mod_cast g.start n) (g.pos n).le

def tol (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma tol_limit : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The lower bound B on the inverse mesh size may depend on the
physical bond length s/R. This allows pure L² density at that scale. -/
theorem mesh_estimate (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ → ℝ → ℝ, ∃ g : Mesh,
      (∀ n, B n ((g.s n : ℝ)/g.R n) ≤ g.R n) ∧
      ∀ n, Estimate d c (tol n) (g.R n) (g.s n) := by
  obtain ⟨c,hc,h⟩ := fine_mesh d
  have ht (n) : 0 < tol n := by unfold tol; positivity
  refine ⟨c,hc,fun B => ?_⟩
  choose R s hR hs hN hδ hb he using fun n => h _ _ (ht n) (ht n) n (B n)
  have hlarge (n) : 1 ≤ R n := by
    have h1 : tol n ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    have h2 := (div_le_one (hR n)).mp ((hδ n).trans h1)
    exact (show (1:ℝ) ≤ s n by exact_mod_cast hs n).trans h2
  have hsmall : Tendsto (fun n => (s n:ℝ)/R n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tol_limit
      (fun n => div_nonneg (Nat.cast_nonneg _) (hR n).le) hδ
  exact ⟨⟨R,s,hlarge,hs,tendsto_atTop_mono hN tendsto_id,hsmall⟩,hb,he⟩

/-- Transfer the per-translation estimate for a finite subfamily along
a single sequence of meshes. -/
lemma pass {c : ℝ} (g : Mesh)
    (h : ∀ n, Estimate d c (tol n) (g.R n) (g.s n))
    {u : Orbitals d} (hu : u.IsState) (S : Finset ℕ) {z : Space d} (hz : z ∈ box d)
    (A : ℕ → Sample d)
    (hm : Tendsto (fun n => (A n).field (g.pos n)) atTop (𝓝 (hu.magnet_bound.toLp _)))
    (htr : Tendsto (fun n => (A n).mass) atTop (𝓝 (S.card : ℝ)))
    (hk : Tendsto (fun n => (A n).kinetic (g.R n) (g.s n)) atTop (𝓝 (∑ i ∈ S, u.gradEnergy i)))
    (hn : Tendsto (fun n => (A n).normal (g.R n) (g.s n)) atTop (𝓝 (∑ i ∈ S, perp u i))) :
    c * changeSq u z - aCost d * volume.real u.occupied ≤ ∑ i ∈ S, tilted u i := by
  have hv := volume_limit hu g.pos hm
  have hz' := shift_limit hu g.pos g.shrinks hm z
  have hleft := (hn.const_mul (thetaVal d)).add (hz'.const_mul c)
  have hright := (hk.sub (htr.const_mul (kappaConst d))).add
    (((tol_limit.const_add 1).mul_const (exchangeDensity d.toNat)).mul hv)
  have he := le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun n =>
    h n (A n) _ (locate_short (g.large n) hz))
  unfold tilted aCost
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul]
  linarith only [he]

/-- The lattice argument at the smaller coefficient controls every
displacement in the cube with the same constant. -/
def FiniteBound (d : Dim) : Prop :=
    ∃ c : ℝ, 0 < c ∧ ∀ (u : Orbitals d), u.IsState → ∀ z ∈ box d, ∀ S : Finset ℕ,
      (∀ i ∈ S, 0 < u.ν i) →
        c * changeSq u z - aCost d * volume.real u.occupied ≤ ∑ i ∈ S, tilted u i

theorem shift_bound_all (ha : FiniteBound d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : Orbitals d), u.IsState → ∀ z ∈ box d,
      c * changeSq u z ≤ u.excess - gap d * (∫ x, u.D₂ x) := by
  obtain ⟨c,hc,h⟩ := ha
  refine ⟨c,hc,fun u hu z hz => ?_⟩
  linarith only [from_subfamilies hu.weights (tilted_series hu) (h u hu z hz)]

theorem tilted_of_finite (ha : FiniteBound d) : TiltedBound d := by
  obtain ⟨c,hc,h⟩ := shift_bound_all ha
  exact ⟨averaged d c,averaged_pos hc,fun u hu =>
    add_le_of_le_sub_left (average_bound hu hc (h u hu))⟩

end RoundDrop.TiltCost
