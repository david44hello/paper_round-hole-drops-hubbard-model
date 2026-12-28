-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupShell
public import RoundDrop.FacesMotion

@[expose] public section
noncomputable section
namespace RoundDrop.Completed

open RoundDrop.Faces

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable {c : Layer d} {s : ℝ} {Q : Window d} {w : ℝ}

/-- A layer with prescribed exterior function, in canonical coordinates. -/
structure Enclosed (c : Layer d) (s : ℝ) (g : Space d → ℝ) : Prop where
  valid : c.Valid
  pocket : ∃ K : Set (Space d), IsCompact K ∧ K ⊆ OptimalBalls.cube d.toNat s ∧
    (∀ᵐ x ∂volume, x ∉ K → x ∉ c.core.occupied) ∧ ∀ x ∉ K, c.ψ x = g x

/-- We only use the already positive cell floor. -/
theorem cell_floor (hσ : 0 < sigma d) (hs : 1 ≤ s) (hc : c.IsCell s) :
    sigma d * (2*s)^(d.toNat-1) ≤ c.energyIn (OptimalBalls.cube d.toNat s) := by
  have hb : BddBelow (cellPrices d) := by
    by_contra h
    exact hσ.ne' (Real.sInf_of_not_bddBelow h)
  have hh : sigma d ≤ c.price s :=
    csInf_le hb (show c.price s ∈ cellPrices d from ⟨c,s,hs,hc,rfl⟩)
  have h : 0 < s := zero_lt_one.trans_le hs
  exact (le_div_iff₀ (by positivity : 0 < (2*s)^(d.toNat-1))).mp hh

theorem cell_positive (hσ : 0 < sigma d) (hs : 1 ≤ s) (hc : c.IsCell s) :
    0 < c.energyIn (OptimalBalls.cube d.toNat s) := by
  have h : 0 < s := zero_lt_one.trans_le hs
  exact lt_of_lt_of_le (by positivity) (cell_floor hσ hs hc)

theorem charge_integrable (hσ : 0 < sigma d) (hs : 1 ≤ s) (hc : c.IsCell s) :
    IntegrableOn (charge c) (OptimalBalls.cube d.toNat s) volume := by
  by_contra h
  exact (cell_positive hσ hs hc).ne' (integral_undef h)

/-- Pull the whole layer back along a rigid coordinate map. -/
def move (t : Tile d) (c : Layer d) : Layer d := ⟨t.move c.core,c.p,c.ψ ∘ t.coord⟩

lemma move_valid (t : Tile d) (hc : c.Valid) : (move t c).Valid := by
  obtain ⟨K,hK⟩ := hc.lip
  refine ⟨t.move_state hc.state, hc.unit, ⟨_, hK.comp t.isometry.lipschitzWith⟩,
    fun x => hc.range _, t.preserves.quasiMeasurePreserving.ae hc.overlap, ?_⟩
  intro v hv
  refine (t.move_form _ v).trans_le ((hc.bound _ (hv.comp_measurePreserving
    t.place_preserves)).trans_eq ?_)
  change (∫ y, allowance c (v ∘ t.place) y) = ∫ x, allowance (move t c) v x
  rw [← t.preserves.integral_comp t.chart.measurableEmbedding (allowance c (v ∘ t.place))]
  simp only [allowance, Function.comp_apply, t.place_coord]
  rfl

lemma charge_move (t : Tile d) (c : Layer d) (x : Space d) :
    charge (move t c) x = charge c (t.coord x) := by
  simp only [charge, Layer.rho, Layer.kineticAt,
    move, t.move_kinetic, t.derivative, Function.comp_apply]
  rfl

def back (Q : Window d) : Tile d := ⟨-(Q.U.symm Q.z), Q.U.symm⟩

lemma back_place (Q : Window d) : (back Q).place = Q.coord := by
  funext x
  simp [back, Tile.place, Window.coord, sub_eq_add_neg]

lemma back_coord (Q : Window d) (x : Space d) : (back Q).coord x = Q.U x + Q.z := by
  simp [back, Tile.coord]

lemma coord_back (Q : Window d) (x : Space d) : Q.coord ((back Q).coord x) = x := by
  rw [← back_place, Tile.place_coord]

lemma inside_eq (Q : Window d) (w : ℝ) :
    Q.inside w = (back Q).place ⁻¹' OptimalBalls.cube d.toNat (Q.s + 4*w) := by
  have : Nonempty (Fin d.toNat) := ⟨firstAxis d⟩
  rw [back_place]
  ext x
  change -4*w < Q.s - Blowup.rad Q x ↔ ∀ i, |Q.coord x i| < Q.s + 4*w
  constructor
  · intro hx i
    exact (Blowup.coord_le_rad Q x i).trans_lt (by linarith)
  intro hx
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun k => |Q.coord x k|)
  unfold Blowup.rad
  rw [← hi]
  linarith [hx i]

theorem energy_pull (Q : Window d) (w : ℝ) (c : Layer d) :
    c.energyIn (Q.inside w) =
      (move (back Q) c).energyIn (OptimalBalls.cube d.toNat (Q.s + 4*w)) := by
  let t := back Q
  let S := OptimalBalls.cube d.toNat (Q.s + 4*w)
  rw [inside_eq]
  change (∫ x in t.place ⁻¹' S, charge c x) = ∫ x in S, charge (move t c) x
  rw [← t.place_preserves.setIntegral_preimage_emb t.chart.symm.measurableEmbedding
    (charge (move t c)) S]
  simp only [charge_move, Tile.coord_place]

lemma compact_cube {r : ℝ} (hr : 0 < r) :
    IsCompact {x : Space d | ∀ i, |x i| ≤ r} := by
  let T : Window d := ⟨0,LinearIsometryEquiv.refl ℝ _,r+1⟩
  have hcl : IsClosed {x : Space d | ∀ i, |x i| ≤ r} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hbox : {x : Space d | ∀ i, |x i| ≤ r} ⊆ Blowup.box T := by
    intro x hx i
    change |(x - 0) i| < r+1
    rw [sub_zero]
    exact (hx i).trans_lt (lt_add_one _)
  have ht : 0 < T.s := add_pos hr one_pos
  exact (isCompact_closedBall T.z (4*T.s)).of_isClosed_subset hcl
    (hbox.trans (Blowup.box_outer T ht))

def outside (d : Dim) : Exterior → Space d → ℝ
  | .half => wall
  | .full => fun _ => 1
  | .empty => fun _ => 0

lemma enclose {e : Exterior} (hs : 1 ≤ Q.s) (hw : 1 ≤ w) (hc : Q.followsWall e w c) :
    Enclosed (move (back Q) c) (Q.s+4*w) (outside d e) := by
  let K : Set (Space d) := {x | ∀ i, |x i| ≤ Q.s + w}
  have hsub : K ⊆ OptimalBalls.cube d.toNat (Q.s+4*w) :=
    fun x hx i => (hx i).trans_lt (by linarith)
  have hK : IsCompact K := compact_cube (by linarith : 0 < Q.s+w)
  have hd (x : Space d) (hx : x ∉ K) : Q.depth ((back Q).coord x) ≤ -w := by
    by_contra! h
    apply hx
    intro i
    have hi := Blowup.coord_le_rad Q ((back Q).coord x) i
    rw [coord_back] at hi
    change -w < Q.s - Blowup.rad Q ((back Q).coord x) at h
    linarith
  refine ⟨move_valid _ hc.1, K, hK, hsub, ?_, ?_⟩
  · filter_upwards [(back Q).preserves.quasiMeasurePreserving.ae hc.2.1] with x hx h
    exact hx (hd x h)
  intro x h
  change c.ψ ((back Q).coord x) = _
  rw [hc.2.2.2 _ (hd x h)]
  cases e <;> simp [Window.tail, Window.height, coord_back, outside, wall]

theorem half (hσ : 0 < sigma d) (hs : 1 ≤ Q.s) (hw : 1 ≤ w)
    (hc : Q.followsWall .half w c) :
    Q.expected .half ≤ c.energyIn (Q.inside w) := by
  obtain ⟨hv,hk⟩ := enclose hs hw hc
  rw [energy_pull]
  have hh : (move (back Q) c).IsCell (Q.s+4*w) := ⟨hv,hk⟩
  apply le_trans _ (cell_floor hσ (by linarith) hh)
  rw [Window.expected, ite_eq_left rfl]
  apply mul_le_mul_of_nonneg_left _ hσ.le
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

end RoundDrop.Completed
