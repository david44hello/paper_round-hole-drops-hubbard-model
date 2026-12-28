-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesCost
public import RoundDrop.Witness

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set
open scoped Classical

variable {d : Dim} {ι : Type} [Fintype ι] {q : ι → Tile d} {ψ : Space d → ℝ}
  {s : ℝ} {c : Layer d}

namespace Tile
variable (t : Tile d)

def place (y : Space d) := t.U y + t.p

lemma place_preserves : MeasurePreserving t.place volume volume :=
  (measurePreserving_add_right volume t.p).comp t.U.measurePreserving

@[simp] lemma place_coord (x) : t.place (t.coord x) = x := by simp [coord,place]
@[simp] lemma coord_place (x) : t.coord (t.place x) = x := by simp [coord,place]

def chart : Space d ≃ₜ Space d where
  toFun := t.coord
  invFun := t.place
  left_inv := t.place_coord
  right_inv := t.coord_place
  continuous_toFun := by unfold coord; fun_prop
  continuous_invFun := by unfold place; fun_prop

lemma isometry : Isometry t.coord := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp [coord, dist_eq_norm, ← map_sub]

lemma box_open (s : ℝ) : IsOpen (t.box s) := by
  have eq : t.box s = ⋂ j, {x | |t.coord x j| < s} := by
    ext x
    simp [box,OptimalBalls.cube]
  rw [eq]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (by unfold coord; fun_prop) continuous_const

lemma derivative (g : Space d → ℝ) (x : Space d) :
    ‖fderiv ℝ (g ∘ t.coord) x‖ = ‖fderiv ℝ g (t.coord x)‖ := by
  let e := t.U.symm.toContinuousLinearEquiv
  change ‖fderiv ℝ (fun y => (g ∘ e) (y-t.p)) x‖ = _
  rw [fderiv_comp_sub, e.comp_right_fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ t.U.symm

end Tile

/-- Each correction is a globally Lipschitz, compactly supported function
strictly inside its box. Thus no trace operation at a box boundary is needed. -/
def patch (c : Layer d) (q : ι → Tile d) (ψ : Space d → ℝ) (x : Space d) :=
  ψ x + ∑ i, (c.ψ ((q i).coord x) - wall ((q i).coord x))

lemma patch_lip (hc : c.IsCell s) (hl : LipschitzWith 1 ψ) (q : ι → Tile d) :
    ∃ K, LipschitzWith K (patch c q ψ) := by
  obtain ⟨K,hK⟩ := hc.1.lip
  let f (i : ι) (x : Space d) := c.ψ ((q i).coord x) - wall ((q i).coord x)
  have hi (i) : LipschitzWith (K+1) (f i) := by
    have hh := (hK.sub (wall_lip d)).comp (q i).isometry.lipschitzWith
    rw [mul_one] at hh
    exact hh
  have hs (t : Finset ι) : ∃ B, LipschitzWith B (fun x => ∑ i ∈ t, f i x) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert i t h ih =>
      obtain ⟨B,hB⟩ := ih
      exact ⟨_,by simpa only [Finset.sum_insert h] using (hi i).add hB⟩
  obtain ⟨B,hB⟩ := hs Finset.univ
  exact ⟨1+B,hl.add hB⟩

lemma patch_compact (hc : c.IsCell s) (hψ : HasCompactSupport ψ) (q : ι → Tile d) :
    HasCompactSupport (patch c q ψ) := by
  obtain ⟨_,K,hK,_,_,he⟩ := hc
  have h (i : ι) : HasCompactSupport (fun x => c.ψ ((q i).coord x) - wall ((q i).coord x)) := by
    have h0 : HasCompactSupport (fun x => c.ψ x - wall x) :=
      HasCompactSupport.intro hK fun x hx => sub_eq_zero.mpr (he x hx)
    exact h0.comp_homeomorph (q i).chart
  have ha (t : Finset ι) : HasCompactSupport
      (fun x => ∑ i ∈ t, (c.ψ ((q i).coord x) - wall ((q i).coord x))) := by
    induction t using Finset.induction_on with
    | empty => exact HasCompactSupport.intro isCompact_empty fun _ _ => Finset.sum_empty
    | insert i t h' ih =>
      simp only [Finset.sum_insert h']
      exact (h i).add ih
  exact hψ.add (ha Finset.univ)

lemma patch_outside (hc : c.IsCell s) {x : Space d} (hx : x ∉ covered s q) :
    patch c q ψ =ᶠ[𝓝 x] ψ := by
  obtain ⟨_,K,hK,hsub,_,he⟩ := hc
  have ho : ∀ᶠ y in 𝓝 x, ∀ i, (q i).coord y ∉ K := by
    refine eventually_all.mpr fun i => ?_
    exact (hK.isClosed.isOpen_compl.preimage (q i).isometry.continuous).mem_nhds
      (fun hy => hx (mem_iUnion.mpr ⟨i,hsub hy⟩))
  filter_upwards [ho] with y hy
  simp [patch, fun i => he _ (hy i)]

lemma Fits.patch_inside (hf : Fits s q ψ) (hc : c.IsCell s) {i : ι} {x : Space d}
    (hx : x ∈ (q i).box s) : patch c q ψ =ᶠ[𝓝 x] c.ψ ∘ (q i).coord := by
  obtain ⟨_,K,_,hsub,_,he⟩ := hc
  filter_upwards [(q i).box_open s |>.mem_nhds hx] with y hy
  rw [patch, Finset.sum_eq_single i, hf.flat i y hy, Function.comp_apply]
  · ring
  · intro j _ hji
    exact sub_eq_zero.mpr (he _ fun hj =>
      Set.disjoint_left.mp (hf.disjoint hji) (hsub hj) hy)
  · simp

lemma Fits.patch_range (hf : Fits s q ψ) (hc : c.IsCell s) (hr : ∀ x, ψ x ∈ Icc (0:ℝ) 1)
    (x : Space d) : patch c q ψ x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ covered s q
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [(hf.patch_inside hc hi).eq_of_nhds]
    exact hc.1.range _
  rw [(patch_outside (ψ := ψ) hc hx).eq_of_nhds]
  exact hr _

end Faces
end RoundDrop
