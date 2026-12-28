-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationUnion

@[expose] public section
noncomputable section
namespace RoundDrop.VarMeasure

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open TopologicalSpace Set OptimalBalls
variable {d : Dim} {E U V : Set (Space d)}

/-- Cost of an arbitrary set by testing open neighborhoods. Only its
values on compact sets enter the content construction. -/
def cost (E K : Set (Space d)) : ℝ≥0∞ :=
  ⨅ (U : Set (Space d)) (_ : IsOpen U) (_ : K ⊆ U), localMass E U

lemma cost_le (E : Set (Space d)) (h : IsOpen V) (hs : U ⊆ V) :
    cost E U ≤ localMass E V :=
  iInf_le_of_le V (iInf_le_of_le h (iInf_le_of_le hs le_rfl))

lemma cost_mono (E : Set (Space d)) (h : U ⊆ V) : cost E U ≤ cost E V :=
  le_iInf fun _ => le_iInf fun ho => le_iInf fun hs => cost_le E ho (h.trans hs)

lemma finite (he : Profile d E) (K : Set (Space d)) : cost E K ≠ ⊤ :=
  ne_top_of_le_ne_top he.2.2 ((cost_le E isOpen_univ (subset_univ K)).trans_eq (total_mass E))

lemma cost_union (E U V : Set (Space d)) : cost E (U ∪ V) ≤ cost E U + cost E V := by
  apply tsub_le_iff_right.mp
  refine le_iInf fun A => le_iInf fun ha => le_iInf fun hua => ?_
  apply tsub_le_iff_right.mpr
  rw [add_comm]
  apply tsub_le_iff_right.mp
  refine le_iInf fun B => le_iInf fun hb => le_iInf fun hvb => ?_
  apply tsub_le_iff_right.mpr
  rw [add_comm]
  exact (cost_le E (ha.union hb) (union_subset_union hua hvb)).trans (subadd E ha hb)

lemma cost_disjoint (E : Set (Space d)) (hu : IsClosed U) (hv : IsClosed V) (hd : Disjoint U V) :
    cost E (U ∪ V) = cost E U + cost E V := by
  obtain ⟨A,B,ha,hb,hua,hvb,hab⟩ := normal_separation hu hv hd
  refine le_antisymm (cost_union E U V) (le_iInf fun W => le_iInf fun hw => le_iInf fun hs => ?_)
  have h₁ := cost_le E (ha.inter hw) (subset_inter hua (subset_union_left.trans hs))
  have h₂ := cost_le E (hb.inter hw) (subset_inter hvb (subset_union_right.trans hs))
  exact (add_le_add h₁ h₂).trans ((superadd E (hab.mono inter_subset_left inter_subset_left)).trans
    (monotone_mass E (union_subset inter_subset_right inter_subset_right)))

def content (he : Profile d E) : Content (Space d) where
  toFun K := (cost E K).toNNReal
  mono' _ _ hs := ENNReal.toNNReal_mono (finite he _) (cost_mono E hs)
  sup_disjoint' K L hd hk hl := by
    rw [Compacts.coe_sup,cost_disjoint E hk hl hd,ENNReal.toNNReal_add (finite he _) (finite he _)]
  sup_le' K L := by
    rw [Compacts.coe_sup,← ENNReal.toNNReal_add (finite he _) (finite he _)]
    exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨finite he _,finite he _⟩) (cost_union _ _ _)

lemma content_apply (he : Profile d E) (K : Compacts (Space d)) :
    content he K = cost E K := ENNReal.coe_toNNReal (finite he _)

/-- Every field used to test U is already supported in a compact subset of U. -/
lemma on_open (he : Profile d E) (hu : IsOpen U) :
    (content he).measure U = localMass E U := by
  rw [Content.measure_apply _ hu.measurableSet,Content.outerMeasure_of_isOpen _ _ hu]
  refine le_antisymm (iSup_le fun K => iSup_le fun hs => ?_) (iSup_le fun φ => ?_)
  · rw [content_apply]
    exact cost_le E hu hs
  let K : Compacts (Space d) := ⟨tsupport φ.1,φ.2.2.1⟩
  refine le_trans ?_ ((content he).le_innerContent K ⟨U,hu⟩ φ.2.2.2.1)
  rw [content_apply]
  refine le_iInf fun W => le_iInf fun _ => le_iInf fun hs => ?_
  exact le_mass E (U := W) ⟨φ.1,φ.2.1,φ.2.2.1,hs,φ.2.2.2.2⟩

theorem exists_measure (he : Profile d E) : ∃ β, PerimeterMeasure E β := by
  have h := (on_open he isOpen_univ).trans (total_mass E)
  exact ⟨(content he).measure,⟨h.trans_lt (lt_top_iff_ne_top.mpr he.2.2)⟩,h,fun _ hu => on_open he hu⟩

end RoundDrop.VarMeasure
