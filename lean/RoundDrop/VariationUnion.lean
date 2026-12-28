-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationTests

@[expose] public section
noncomputable section
namespace RoundDrop.VarMeasure

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Set
variable {d : Dim} {U V : Set (Space d)}

lemma cutoff {K : Set (Space d)} (hk : IsClosed K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ f : Space d → ℝ, ContDiff ℝ 1 f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      tsupport f ⊆ U ∧ Disjoint K (tsupport fun x => 1-f x) := by
  obtain ⟨W,hwo,hkw,hwu⟩ := normal_exists_closure_subset hk hu hs
  obtain ⟨A,hao,hka,haw⟩ := normal_exists_closure_subset hk hwo hkw
  obtain ⟨f,hf,hr,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    hwo isClosed_closure haw
  refine ⟨f,hf,fun x => hr (mem_range_self x),?_,?_⟩
  · rwa [tsupport,hsupp]
  have hz : tsupport (fun x => 1-f x) ⊆ Aᶜ := by
    apply closure_minimal _ hao.isClosed_compl
    intro x hx h
    exact hx (sub_eq_zero.mpr ((hone x).mp (subset_closure h)).symm)
  exact Set.disjoint_left.mpr fun _ hx hy => hz hy (hka hx)

set_option maxHeartbeats 800000 in
lemma split_test (hu : IsOpen U) (hv : IsOpen V) (φ : Test (U ∪ V)) :
    ∃ u : Test U, ∃ v : Test V, u.1 + v.1 = φ.1 := by
  let K := tsupport φ.1 ∩ Vᶜ
  have hk : IsClosed K := (isClosed_tsupport _).inter hv.isClosed_compl
  have hs : K ⊆ U := fun _ hx => (φ.2.2.2.1 hx.1).resolve_right hx.2
  obtain ⟨f,hf,hr,hu',hv'⟩ := cutoff hk hu hs
  let g (x : Space d) := 1 - f x
  have hg : ContDiff ℝ 1 g := contDiff_const.sub hf
  have ht : tsupport (fun x => g x • φ.1 x) ⊆ V := by
    intro x hx
    by_contra h
    exact Set.disjoint_left.mp hv' ⟨tsupport_smul_subset_right g φ.1 hx,h⟩
      (tsupport_smul_subset_left g φ.1 hx)
  have hn (x) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : ‖a • φ.1 x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans (φ.2.2.2.2 x)
  let u : Test U := ⟨fun x => f x • φ.1 x,hf.smul φ.2.1,φ.2.2.1.smul_left (f := f),
    (tsupport_smul_subset_left f φ.1).trans hu',fun x => hn x (f x) (hr x)⟩
  let v : Test V := ⟨fun x => g x • φ.1 x,hg.smul φ.2.1,φ.2.2.1.smul_left (f := g),ht,
    fun x => hn x (g x) ⟨sub_nonneg.mpr (hr x).2,sub_le_self _ (hr x).1⟩⟩
  refine ⟨u,v,?_⟩
  funext x
  change f x • φ.1 x + (1-f x) • φ.1 x = _
  rw [← add_smul,add_sub_cancel,one_smul]

lemma subadd (E : Set (Space d)) (hu : IsOpen U) (hv : IsOpen V) :
    localMass E (U ∪ V) ≤ localMass E U + localMass E V := by
  refine iSup_le fun φ => ?_
  obtain ⟨u,v,he⟩ := split_test hu hv φ
  change ENNReal.ofReal (flux E φ.1) ≤ _
  rw [← he, flux_add E u v]
  exact ENNReal.ofReal_add_le.trans (add_le_add (le_mass E u) (le_mass E v))

end RoundDrop.VarMeasure
