-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PayMass
public import RoundDrop.DirectionChoice

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Splice
open scoped Classical
namespace Payment
variable {d : Dim} {u : Orbitals d} {w B err D : ℝ} {Q : Window d} {e : Exterior}
  {p : Direction} {m : Space d → Direction}

def cap (Q : Window d) (w : ℝ) (p : Direction) (m : Space d → Direction) :=
  {x ∈ shell Q w | ‖m x + p‖ ≤ 4/w}

lemma combine (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (hu : u.IsState)
    (hb : 0 < B) (h : Charges Q e u w B err) (hm : Measurable m) (hD : 0 < D)
    (hc : volume.real (cap Q w p m) ≤ D * (volume.real (shell Q w) / w^2)) :
    ∃ J, Pays Q e u w B m p J ∧ (∫ x in Q.inside w, J x) ≤ (5 + D) * err := by
  have ht : MeasurableSet (cap Q w p m) :=
    (Shell.shell_meas Q w).inter (measurableSet_le (hm.add_const _).norm measurable_const)
  have hv : volume (cap Q w p m) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hx => hx.1) (Shell.shell_ne hw hs)
  have hf := basic_bound hw hs hu h
  have hg := kin_bound hu h
  have hr := loss_bound hb hu h
  have ha := of_area ht.nullMeasurableSet hv
    (hc.trans (mul_le_mul_of_nonneg_left h.area hD.le))
  let J (x : Space d) :=
    basic Q e u w x + kin Q u w x + loss Q u w B x + flag (cap Q w p m) x
  have hj : Bound J (err + err + err + err + err + D*err) :=
    (((hf.add hg).add hr).add ha)
  have hall (x) : basic Q e u w x ≤ J x ∧ kin Q u w x ≤ J x ∧
      loss Q u w B x ≤ J x ∧ flag (cap Q w p m) x ≤ J x := by
    unfold J
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hf.pos x,hg.pos x,hr.pos x,ha.pos x]
  refine ⟨J,⟨hj.integrable.integrableOn,Eventually.of_forall fun x _ => hj.pos x,
    Eventually.of_forall fun x _ => (hall x).1,?_,?_,?_⟩,?_⟩
  · filter_upwards with x hx
    simpa only [kin,Set.indicator_of_mem hx] using (hall x).2.1
  · filter_upwards with x hx
    simpa only [loss,Set.indicator_of_mem hx] using (hall x).2.2.1
  · filter_upwards with x hx hy
    have hm' : x ∈ cap Q w p m := ⟨hx,hy⟩
    simpa only [flag,Set.indicator_of_mem hm'] using (hall x).2.2.2
  · refine (setIntegral_le_integral hj.integrable (Eventually.of_forall hj.pos)).trans
      (hj.cost.trans_eq ?_)
    ring

end Payment

/-- The common majorant has five costs charged to the window estimate
and one more for the cap, chosen by averaging directions. -/
theorem funding (d : Dim) : Splice.Funding d := by
  intro B hB θ C₀ h₀
  obtain ⟨C,hC,geom⟩ := Shell.geometry d B hB θ C₀ h₀
  obtain ⟨D,hD,hdir⟩ := direction_choice d
  refine ⟨(5+D)*C,by positivity,fun w hw => ?_⟩
  obtain ⟨K,r,s,hK,hr,hs,h⟩ := geom w hw
  refine ⟨K,r,max s (32*w^2),hK,hr,hs.trans (le_max_left _ _),fun Q e u hQ hu => ?_⟩
  obtain ⟨hs',hq⟩ := max_le_iff.mp hQ
  refine ⟨hq,fun m hm => ?_⟩
  obtain ⟨p,hp,hc⟩ := hdir w hw _ (Shell.shell_meas Q w) (Shell.shell_ne hw hq) m hm
  refine ⟨p,hp,?_⟩
  rw [mul_assoc]
  exact Payment.combine hw hq hu.1 (hB w hw) (h Q e u hs' hu) hm hD hc

end RoundDrop
