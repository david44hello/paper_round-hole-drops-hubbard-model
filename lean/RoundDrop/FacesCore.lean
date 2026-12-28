-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesPaste
public import RoundDrop.StateBase

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set
open scoped Classical

variable {d : Dim} {ι : Type} [Fintype ι] {q : ι → Tile d} {ψ : Space d → ℝ}
  {s : ℝ} {c : Layer d} {u a : Orbitals d}

def test (t : Tile d) (s : ℝ) (v : Space d → Spinor) :=
  (OptimalBalls.cube d.toNat s).indicator (v ∘ t.place)

/-- Spatial direct sum of compact cores alone. The test is pulled back to
the original box, and the spin is left unchanged. -/
structure CoreSum (a : Orbitals d) (s : ℝ) (q : ι → Tile d) (u : Orbitals d) : Prop where
  state : u.IsState
  inside : ∀ i, ∀ᵐ x ∂volume, x ∈ (q i).box s →
    u.rho x = a.rho ((q i).coord x) ∧
    u.kineticAt x = a.kineticAt ((q i).coord x) ∧
    (x ∈ u.occupied → u.spin x = a.spin ((q i).coord x))
  outside : ∀ᵐ x ∂volume, x ∉ covered s q → u.rho x = 0 ∧ u.kineticAt x = 0
  form : ∀ v : Space d → Spinor, MemLp v 2 volume →
    u.gammaForm v = ∑ i, a.gammaForm (test (q i) s v)

def allowance (c : Layer d) (v : Space d → Spinor) (x : Space d) :=
  (1 - c.ψ x ^ 2) * ‖c.P x (v x)‖ ^ 2

lemma layer_projection (c : Layer d) (x : Space d) (z : Spinor) :
    c.P x z = if c.ψ x ≠ 0 then pauliProject c.p z else c.core.P x z := by
  by_cases h : c.ψ x = 0 <;> simp [Layer.P,Layer.occupied,Layer.spin,Orbitals.P,h]

lemma allowance_int (hu : c.core.IsState) (hp : ‖c.p‖ = 1)
    (hl : Continuous c.ψ) (hr : ∀ x, c.ψ x ∈ Icc (0:ℝ) 1)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    Integrable (allowance c v) volume := by
  have ht : MemLp (fun x => pauliProject c.p (v x)) 2 volume := by
    refine hv.mono ?_ (Eventually.of_forall fun x => SpinFrame.pauliProject_norm_le hp _)
    have h0 : AEMeasurable (fun _ : Space d => c.p) volume := aemeasurable_const
    have hm := Smooth.proj_smooth.continuous.measurable.comp_aemeasurable
      (h0.prodMk hv.aemeasurable)
    exact hm.aestronglyMeasurable
  have hz : MeasurableSet {x | c.ψ x ≠ 0} := (isClosed_eq hl continuous_const).isOpen_compl.measurableSet
  have hc : MemLp (fun x => c.P x (v x)) 2 volume := by
    simp_rw [layer_projection]
    exact MemLp.piecewise hz.nullMeasurableSet (ht.restrict _) ((hu.projected hv).restrict _)
  refine (hc.integrable_norm_pow (p := 2) (by decide)).bdd_mul (c := 1)
    ((continuous_const.sub (hl.pow 2)).aestronglyMeasurable) ?_
  filter_upwards with x
  have h := pow_le_one₀ (hr x).1 (hr x).2 (n := 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
  exact sub_le_self _ (sq_nonneg _)

lemma cube_meas (d : Dim) (s : ℝ) : MeasurableSet (OptimalBalls.cube d.toNat s) := by
  rw [show OptimalBalls.cube d.toNat s = ⋂ j, {x : Space d | |x j| < s} by
    ext x; simp [OptimalBalls.cube]]
  exact MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) measurable_const

lemma allowance_box (hc : c.Valid) (t : Tile d) (s : ℝ)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    c.core.gammaForm (test t s v) ≤
      ∫ x in t.box s, (1 - c.ψ (t.coord x) ^ 2) * ‖c.P (t.coord x) (v x)‖ ^ 2 := by
  have hm := cube_meas d s
  have ht : MemLp (test t s v) 2 volume :=
    (hv.comp_measurePreserving t.place_preserves).indicator hm.nullMeasurableSet
  refine (hc.bound _ ht).trans_eq ?_
  have he : allowance c (test t s v) =
      (OptimalBalls.cube d.toNat s).indicator (allowance c (v ∘ t.place)) := by
    funext y
    by_cases hy : y ∈ OptimalBalls.cube d.toNat s
    · simp [allowance,test,hy]
    simp [allowance,test,hy,Layer.P,SpinFrame.pauliProject_zero_right]
  change (∫ x, allowance c (test t s v) x) = _
  rw [he, integral_indicator hm, ← t.integral]
  simp [allowance]

def assembled (c : Layer d) (q : ι → Tile d) (ψ : Space d → ℝ) (u : Orbitals d) : Layer d :=
  ⟨u,c.p,patch c q ψ⟩

lemma CoreSum.overlap (hu : CoreSum c.core s q u) (hf : Fits s q ψ) (hc : c.IsCell s) :
    ∀ᵐ x ∂volume, x ∈ u.occupied → patch c q ψ x ≠ 0 → u.spin x = c.p := by
  have ho : ∀ᵐ x ∂volume, ∀ i, (q i).coord x ∈ c.core.occupied →
      c.ψ ((q i).coord x) ≠ 0 → c.core.spin ((q i).coord x) = c.p :=
    ae_all_iff.mpr fun i => (q i).preserves.quasiMeasurePreserving.ae hc.1.overlap
  filter_upwards [ho,ae_all_iff.mpr hu.inside,hu.outside] with x hx hi he
  intro hm hp
  have h : x ∈ covered s q := by
    by_contra hn
    exact (ne_of_gt (show 0 < u.rho x from hm)) (he hn).1
  obtain ⟨i,hix⟩ := mem_iUnion.mp h
  obtain ⟨hρ,_,hspin⟩ := hi i hix
  rw [hspin hm]
  apply hx i
  · change 0 < c.core.rho _
    rw [← hρ]
    exact hm
  · rw [(hf.patch_inside hc hix).eq_of_nhds] at hp
    exact hp

lemma CoreSum.projection (hu : CoreSum c.core s q u) (hf : Fits s q ψ) (hc : c.IsCell s)
    (i : ι) : ∀ᵐ x ∂volume.restrict ((q i).box s), ∀ z,
      (assembled c q ψ u).P x z = c.P ((q i).coord x) z := by
  filter_upwards [ae_restrict_of_ae (hu.inside i), ae_restrict_mem ((q i).measurable_box s)]
    with x hh hx
  obtain ⟨hρ,_,hspin⟩ := hh hx
  have hm : x ∈ u.occupied ↔ (q i).coord x ∈ c.core.occupied := by
    simp only [Orbitals.occupied,mem_ofPred_eq,hρ]
  intro z
  rw [layer_projection,layer_projection]
  simp only [assembled, (hf.patch_inside hc hx).eq_of_nhds, Function.comp_apply, Orbitals.P]
  by_cases ho : x ∈ u.occupied
  · simp [ho, hm.mp ho, hspin ho]
  simp [ho,hm.not.mp ho]

/-- Combining the quadratic inequalities for the individual cells.
In particular, disjointness is used for the form bound as well as for area. -/
theorem CoreSum.valid (hu : CoreSum c.core s q u) (hf : Fits s q ψ) (hc : c.IsCell s)
    (hl : LipschitzWith 1 ψ) (hr : ∀ x, ψ x ∈ Icc (0:ℝ) 1) :
    (assembled c q ψ u).Valid := by
  obtain ⟨K,hK⟩ := patch_lip hc hl q
  have hr' := hf.patch_range hc hr
  refine ⟨hu.state,hc.1.unit,⟨K,hK⟩,hr',hu.overlap hf hc,?_⟩
  intro v hv
  let g := assembled c q ψ u
  have hi : Integrable (allowance g v) volume :=
    allowance_int (c := g) hu.state hc.1.unit hK.continuous hr' hv
  have hn : 0 ≤ᵐ[volume] allowance g v := by
    filter_upwards with x
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (hr' x).1 (hr' x).2)) (sq_nonneg _)
  change u.gammaForm v ≤ ∫ x, allowance g v x
  refine le_trans ?_ (setIntegral_le_integral (s := covered s q) hi hn)
  rw [hu.form v hv, covered, integral_iUnion_fintype (fun i => (q i).measurable_box s)
    hf.disjoint (fun _ => hi.integrableOn)]
  refine Finset.sum_le_sum fun i _ => (allowance_box hc.1 (q i) s hv).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [hu.projection hf hc i, ae_restrict_mem ((q i).measurable_box s)] with x hp hx
  have he : g.ψ x = c.ψ ((q i).coord x) := (hf.patch_inside hc hx).eq_of_nhds
  change _ = (1 - g.ψ x ^ 2) * ‖(assembled c q ψ u).P x (v x)‖ ^ 2
  rw [hp,he]

end Faces
end RoundDrop
