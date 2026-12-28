-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Shell
public import RoundDrop.SpliceFunding
public import RoundDrop.SpliceIntegral

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Splice
open scoped Classical
namespace Payment
variable {d : Dim} {u : Orbitals d} {w B err : ℝ} {Q : Window d} {e : Exterior}

/-- A majorant on the whole space. We will restrict it to the window only at the end. -/
structure Bound (f : Space d → ℝ) (t : ℝ) : Prop where
  integrable : Integrable f volume
  pos : ∀ x, 0 ≤ f x
  cost : (∫ x, f x) ≤ t

lemma Bound.add {f g : Space d → ℝ} {a b : ℝ} (hf : Bound f a) (hg : Bound g b) :
    Bound (fun x => f x + g x) (a+b) := by
  refine ⟨hf.integrable.add hg.integrable,fun x => add_nonneg (hf.pos x) (hg.pos x),?_⟩
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.cost hg.cost

lemma of_area {A : Set (Space d)} (ha : NullMeasurableSet A volume) (hv : volume A ≠ ⊤)
    (h : volume.real A ≤ err) : Bound (flag A) err := by
  refine ⟨(integrable_indicator_iff₀ ha).mpr (integrableOn_const hv),
    Set.indicator_nonneg (fun _ _ => zero_le_one),?_⟩
  unfold flag
  rw [integral_indicator₀ ha,setIntegral_const,smul_eq_mul,mul_one]
  exact h

lemma surface (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (h : Charges Q e u w B err) :
    Bound (fun x => flag (shell Q w) x / w^2) err := by
  have ha := (Shell.shell_meas Q w).nullMeasurableSet (μ := volume)
  have hv := Shell.shell_ne hw hs
  have hm := of_area ha hv le_rfl
  refine ⟨hm.integrable.div_const _,fun x => div_nonneg (hm.pos x) (sq_nonneg _),?_⟩
  rw [integral_div]
  exact (div_le_div_of_nonneg_right hm.cost (sq_nonneg _)).trans h.area

lemma mismatch_bound (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (hu : u.IsState)
    (h : Charges Q e u w B err) : Bound (flag (mismatch Q e u)) err := by
  refine of_area ((Shell.rim_meas Q).nullMeasurableSet.inter (Shell.missing_meas hu Q e))
    (measure_ne_top_of_subset ?_ (Shell.shell_ne hw hs)) h.mismatch
  exact fun x hx => ⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩

lemma wall_bound (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (h : Charges Q e u w B err) :
    Bound (flag (wallSet Q e w)) err := by
  have ho : MeasurableSet (Q.inside w) := (Shell.depth_lip Q).continuous.measurable measurableSet_Ioi
  have hh : Measurable (Q.height) := by unfold Window.height Window.coord; fun_prop
  have ht : MeasurableSet (wallZone Q w) :=
    ho.inter (((Shell.depth_lip Q).continuous.measurable measurableSet_Iic).inter
      (hh measurableSet_Icc))
  rw [wallSet]
  split
  · next he =>
      exact of_area ht.nullMeasurableSet
        (measure_ne_top_of_subset Set.inter_subset_left (inside_ne hw hs)) (h.wall he)
  exact of_area MeasurableSet.empty.nullMeasurableSet (by simp)
    (by simpa using (div_nonneg measureReal_nonneg (sq_nonneg _)).trans h.area)

lemma basic_bound (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (hu : u.IsState)
    (h : Charges Q e u w B err) : Bound (basic Q e u w) (err + err + err) :=
  ((surface hw hs h).add (mismatch_bound hw hs hu h)).add (wall_bound hw hs h)

def kin (Q : Window d) (u : Orbitals d) (w : ℝ) (x : Space d) :=
  (turnZone Q w).indicator u.kineticAt x / w^2

def loss (Q : Window d) (u : Orbitals d) (w B : ℝ) (x : Space d) :=
  B * (buffer Q w).indicator (fun y => u.D₂ y + u.D₃ y) x

lemma kin_bound (hu : u.IsState) (h : Charges Q e u w B err) : Bound (kin Q u w) err := by
  have hk (x) : 0 ≤ u.kineticAt x :=
    tsum_nonneg fun i => mul_nonneg (hu.weights i).1 (u.orbital_nonneg i x)
  refine ⟨(hu.trial.kinetic_integral.1.indicator (Shell.turn_meas Q w)).div_const _,
    fun x => div_nonneg (Set.indicator_nonneg (fun y _ => hk y) x) (sq_nonneg _),?_⟩
  simp only [kin,integral_div,integral_indicator (Shell.turn_meas Q w)]
  exact h.kinetic

lemma loss_bound (hb : 0 < B) (hu : u.IsState) (h : Charges Q e u w B err) :
    Bound (loss Q u w B) err := by
  have hm : MeasurableSet (buffer Q w) :=
    (Shell.depth_lip Q).continuous.measurable measurableSet_Icc
  have hn (x) : 0 ≤ u.D₂ x + u.D₃ x :=
    add_nonneg (tsum_nonneg fun i => mul_nonneg (hu.weights i).1
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Rigidity.d3_nonneg u x)
  refine ⟨((hu.normal_integral.1.add hu.translate_integrable).indicator hm).const_mul _,
    fun x => mul_nonneg hb.le (Set.indicator_nonneg (fun y _ => hn y) x),?_⟩
  simp only [loss,integral_const_mul,integral_indicator hm]
  exact h.defects

end Payment

end RoundDrop
