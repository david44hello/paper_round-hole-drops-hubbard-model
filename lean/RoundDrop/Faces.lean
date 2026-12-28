-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesBall
public import RoundDrop.FacesCount
public import RoundDrop.Pressure

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1

variable {d : Dim} {s : ℝ} {c : Layer d}

namespace Faces

private lemma edge_small (d : Dim) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, C * L^(d.toNat-2) < η * L^(d.toNat-1) := by
  filter_upwards [eventually_gt_atTop (C/η), eventually_gt_atTop 0] with L hL hp
  have hd : d.toNat-1 = 1+(d.toNat-2) := by cases d <;> decide
  rw [hd, pow_add, pow_one, ← mul_assoc]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀' hη).mp hL) (pow_pos hp _)

/-- Nonnegativity follows from the bulk lower bound and the *signed*
expansion on any one polytope. No sign is assumed in counting tiles. -/
theorem cell_nonnegative (hb : SurfaceOrder d) (hg : FiniteGluing d)
    (hc : c.IsCell s) (hs : 1 ≤ s) : 0 ≤ c.price s := by
  obtain ⟨P,_⟩ := near_ball d zero_lt_one
  obtain ⟨C,_,he⟩ := P.expansion hg hc hs
  by_contra! hn
  have hp : 0 < -(c.price s * P.surface) :=
    neg_pos.mpr (mul_neg_of_neg_of_pos hn P.surface_pos)
  obtain ⟨L,⟨u,hu,_,h⟩,hL⟩ := (he.and (edge_small d C hp)).exists
  have h0 := price_nonnegative hu (exchangeDensity_pos d).le hb
  linarith [(abs_le.mp h).2]

private lemma trace_control (d : Dim) (a C : ℝ) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ,
      |t - L^d.toNat - a * L^(d.toNat-1)| ≤ C * L^(d.toNat-2) →
        0 < t ∧ |t - L^d.toNat| ≤ (C + |a|) * L^(d.toNat-1) := by
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (C + |a|)] with L hL hbig
  intro t ht
  have hp := zero_lt_one.trans_le hL
  have h : |t - L^d.toNat| ≤ (C + |a|) * L^(d.toNat-1) := by
    have h₁ := pow_le_pow_right₀ hL (show d.toNat-2 ≤ d.toNat-1 by omega)
    rw [add_mul]
    have h₂ := abs_add_le (t-L^d.toNat-a*L^(d.toNat-1)) (a*L^(d.toNat-1))
    rw [sub_add_cancel,abs_mul,abs_of_pos (pow_pos hp _)] at h₂
    exact h₂.trans (add_le_add (ht.trans (mul_le_mul_of_nonneg_left h₁ hC.le)) le_rfl)
  have hh := mul_lt_mul_of_pos_right hbig (pow_pos hp (d.toNat-1))
  rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide)] at hh
  exact ⟨by linarith [(abs_le.mp h).1], h⟩

end Faces

/-- Proposition 6.1 before inward scaling and rounding. All polytope
geometry and large-scale estimates are included. The remaining local input
is spectral realization of the finite wall replacements. -/
theorem faceTrials_of_gluing (hb : SurfaceOrder d) (hg : Faces.FiniteGluing d) :
    FaceTrials d := by
  rintro _ ⟨c,s,hs,hc,rfl⟩ ε hε
  have hr := Faces.cell_nonnegative hb hg hc hs
  have ha : 0 ≤ area d := ENNReal.toReal_nonneg
  let r := c.price s
  have h0 : 0 < r * area d + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hr ha) one_pos
  let δ := (ε/2) / (r * area d + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) h0
  obtain ⟨P,hP⟩ := Faces.near_ball d hδ
  obtain ⟨C,hC,he⟩ := P.expansion hg hc hs
  have harea : r * P.surface ≤ r * area d + ε/2 := by
    have hδ' : δ * (r * area d + 1) = ε/2 := div_mul_cancel₀ _ h0.ne'
    refine (mul_le_mul_of_nonneg_left hP hr).trans ?_
    change r * ((1+δ)*area d) ≤ _
    linarith
  let a := Faces.massRate c s * P.surface
  refine ⟨C+|a|, add_pos_of_pos_of_nonneg hC (abs_nonneg _), ?_⟩
  filter_upwards [he, Faces.trace_control d a C hC, Faces.edge_small d C (half_pos hε),
    eventually_gt_atTop 0] with L h htrace hedge hL
  obtain ⟨u,hu,hm,hp⟩ := h
  rw [← mul_assoc (Faces.massRate c s)] at hm
  obtain ⟨ht,hbound⟩ := htrace u.trace hm
  refine ⟨u,hu,ht,hbound,?_⟩
  have hs' := mul_le_mul_of_nonneg_right harea (pow_pos hL (d.toNat-1)).le
  change |u.price - r * (P.surface * L^(d.toNat-1))| ≤ _ at hp
  change u.price ≤ (r * area d + ε) * L^(d.toNat-1)
  linarith [(abs_le.mp hp).2]

end RoundDrop
