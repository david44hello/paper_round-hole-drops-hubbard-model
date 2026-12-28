-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.CompletedPack

@[expose] public section
noncomputable section
namespace RoundDrop.Completed

open RoundDrop.Faces

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

open Set

variable {ι : Type} [Fintype ι] {c : Layer d} {b s R : ℝ} {q : ι → Tile d} {u : Orbitals d}

/-- Each translate contributes only its difference from the constant
phase at its boundary. The background is a single wall across the large
cube. The small boxes are entirely in one of its two flat regions. -/
def fill (c : Layer d) (q : ι → Tile d) (b : ℝ) (x : Space d) :=
  wall x + ∑ i, (c.ψ ((q i).coord x) - b)

def repeatLayer (c : Layer d) (q : ι → Tile d) (b : ℝ) (u : Orbitals d) : Layer d :=
  ⟨u,c.p,fill c q b⟩

lemma fill_lip (hc : c.Valid) (q : ι → Tile d) (b : ℝ) :
    ∃ K, LipschitzWith K (fill c q b) := by
  obtain ⟨K,hK⟩ := hc.lip
  let f (i : ι) (x : Space d) := c.ψ ((q i).coord x) - b
  have hi (i) : LipschitzWith (K*1 + 0) (f i) :=
    (hK.comp (q i).isometry.lipschitzWith).sub (LipschitzWith.const b)
  have hsum (S : Finset ι) : ∃ B, LipschitzWith B (fun x => ∑ i ∈ S, f i x) := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i S hn ih =>
      obtain ⟨B,hB⟩ := ih
      exact ⟨_, by simpa only [Finset.sum_insert hn] using (hi i).add hB⟩
  obtain ⟨B,hB⟩ := hsum Finset.univ
  exact ⟨1+B,(wall_lip d).add hB⟩

lemma fill_off (hc : Enclosed c s (fun _ => b)) {x : Space d} (hx : x ∉ covered s q) :
    fill c q b =ᶠ[𝓝 x] wall := by
  obtain ⟨K,hK,hsub,_,he⟩ := hc.pocket
  have ho : ∀ᶠ y in 𝓝 x, ∀ i, (q i).coord y ∉ K := by
    apply eventually_all.mpr
    intro i
    exact (hK.isClosed.isOpen_compl.preimage (q i).isometry.continuous).mem_nhds
      fun h => hx (mem_iUnion.mpr ⟨i,hsub h⟩)
  filter_upwards [ho] with y hy
  simp [fill, fun i => he _ (hy i)]

lemma fill_on (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R)
    {x : Space d} {i : ι} (hx : x ∈ (q i).box s) :
    fill c q b =ᶠ[𝓝 x] c.ψ ∘ (q i).coord := by
  obtain ⟨K,_,hsub,_,he⟩ := hc.pocket
  filter_upwards [(q i).box_open s |>.mem_nhds hx] with y hy
  rw [fill, Finset.sum_eq_single i, hq.flat i y hy, Function.comp_apply]
  · ring
  · intro j _ hji
    exact sub_eq_zero.mpr (he _ fun hj =>
      Set.disjoint_left.mp (hq.disjoint hji) (hsub hj) hy)
  · simp

lemma fill_range (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R) (x : Space d) :
    fill c q b x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ covered s q
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [(fill_on hc hq hi).eq_of_nhds]
    exact hc.valid.range _
  rw [(fill_off hc hx).eq_of_nhds]
  exact wall_range _

lemma repeat_overlap (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R)
    (hu : CoreSum c.core s q u) :
    ∀ᵐ x ∂volume, x ∈ u.occupied → fill c q b x ≠ 0 → u.spin x = c.p := by
  have ho : ∀ᵐ x ∂volume, ∀ i, (q i).coord x ∈ c.core.occupied →
      c.ψ ((q i).coord x) ≠ 0 → c.core.spin ((q i).coord x) = c.p :=
    ae_all_iff.mpr fun i => (q i).preserves.quasiMeasurePreserving.ae hc.valid.overlap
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
  rw [(fill_on hc hq hix).eq_of_nhds] at hp
  exact hp

lemma repeat_projection (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R)
    (hu : CoreSum c.core s q u) (i : ι) :
    ∀ᵐ x ∂volume.restrict ((q i).box s), ∀ z,
      (repeatLayer c q b u).P x z = c.P ((q i).coord x) z := by
  filter_upwards [ae_restrict_of_ae (hu.inside i), ae_restrict_mem ((q i).measurable_box s)]
    with x hh hx
  obtain ⟨hρ,_,hspin⟩ := hh hx
  have hm : x ∈ u.occupied ↔ (q i).coord x ∈ c.core.occupied := by
    simp only [Orbitals.occupied,mem_ofPred_eq,hρ]
  intro z
  rw [layer_projection,layer_projection]
  simp only [repeatLayer,(fill_on hc hq hx).eq_of_nhds,Function.comp_apply,Orbitals.P]
  by_cases ho : x ∈ u.occupied
  · simp [ho, hm.mp ho, hspin ho]
  simp [ho,hm.not.mp ho]

/-- As in the face construction, only the compact cores are summed.
The single common sea has one projection bound on the union. -/
lemma repeat_valid (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R)
    (hu : CoreSum c.core s q u) : (repeatLayer c q b u).Valid := by
  obtain ⟨K,hK⟩ := fill_lip hc.valid q b
  have hr := fill_range hc hq
  refine ⟨hu.state,hc.valid.unit,⟨K,hK⟩,hr,repeat_overlap hc hq hu,?_⟩
  intro v hv
  let g := repeatLayer c q b u
  have hi : Integrable (allowance g v) volume :=
    allowance_int (c := g) hu.state hc.valid.unit hK.continuous hr hv
  have hn : 0 ≤ᵐ[volume] allowance g v := by
    filter_upwards with x
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (hr x).1 (hr x).2)) (sq_nonneg _)
  change u.gammaForm v ≤ ∫ x, allowance g v x
  refine le_trans ?_ (setIntegral_le_integral (s := covered s q) hi hn)
  rw [hu.form v hv, covered, integral_iUnion_fintype (fun i => (q i).measurable_box s)
    hq.disjoint (fun _ => hi.integrableOn)]
  refine Finset.sum_le_sum fun i _ => (allowance_box hc.valid (q i) s hv).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [repeat_projection hc hq hu i, ae_restrict_mem ((q i).measurable_box s)]
    with x hp hx
  have he : g.ψ x = c.ψ ((q i).coord x) := (fill_on hc hq hx).eq_of_nhds
  change _ = (1 - g.ψ x ^ 2) * ‖(repeatLayer c q b u).P x (v x)‖ ^ 2
  rw [hp,he]

theorem repeated_cell (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R)
    (hu : CoreSum c.core s q u) : (repeatLayer c q b u).IsCell R := by
  obtain ⟨K,hK,hsub,hbox⟩ := hq.room
  refine ⟨repeat_valid hc hq hu,K,hK,hbox,?_,?_⟩
  · filter_upwards [hu.outside] with x hx ho
    change ¬ 0 < u.rho x
    rw [(hx (mt (@hsub x) ho)).1]
    exact lt_irrefl _
  intro x hx
  exact (fill_off hc (mt (@hsub x) hx)).eq_of_nhds

theorem cores (hc : Enclosed c s (fun _ => b)) (hq : Packing q s b R) :
    ∃ u, CoreSum c.core s q u := by
  obtain ⟨K,_,hsub,ho,_⟩ := hc.pocket
  have hoff : ∀ᵐ x ∂volume, x ∉ OptimalBalls.cube d.toNat s → x ∉ c.core.occupied :=
    ho.mono fun x hx h => hx (mt (@hsub x) h)
  exact direct_of_motion (rigid_motion d) c.core s hc.valid.state hoff ι q hq.disjoint

end RoundDrop.Completed
