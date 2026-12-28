-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesCost
public import OptimalBalls.PolyCubes

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set
open scoped Classical

variable {d : Dim} {m : ℕ} {ν : Fin m → Space d} {s b : ℝ}

def body (ν : Fin m → Space d) (b : ℝ) := OptimalBalls.poly ν (fun _ => b)
def shell (ν : Fin m → Space d) (b : ℝ) := body ν b \ body ν (b-1)

lemma body_open (ν : Fin m → Space d) (b : ℝ) : IsOpen (body ν b) := by
  rw [show body ν b = ⋂ i, {x | inner ℝ x (ν i) < b} by ext; simp [body, OptimalBalls.poly]]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_id.inner continuous_const) continuous_const

lemma slab_dist {v : Space d} (hv : ‖v‖ = 1) (x y : Space d) :
    inner ℝ x v - inner ℝ y v ≤ ‖x-y‖ := by
  rw [← inner_sub_left]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [hv, mul_one]))

section
variable [Nonempty (Fin m)]

def closest (ν : Fin m → Space d) (x : Space d) :=
  (Finite.exists_max fun k => inner ℝ x (ν k)).choose

lemma closest_ge (ν : Fin m → Space d) (x : Space d) (k : Fin m) :
    inner ℝ x (ν k) ≤ inner ℝ x (ν (closest ν x)) :=
  (Finite.exists_max fun i => inner ℝ x (ν i)).choose_spec k

/-- Clamped inward distance to the nearest supporting plane. -/
def cutoff (ν : Fin m → Space d) (b : ℝ) (x : Space d) :=
  min 1 (max (b - inner ℝ x (ν (closest ν x))) 0)

lemma skin (hu : ∀ k, ‖ν k‖ = 1) (hb : Bornology.IsBounded (body ν b)) :
    Skin (body ν b) (shell ν b) (cutoff ν b) := by
  have hl : LipschitzWith 1 (fun x => b - inner ℝ x (ν (closest ν x))) := by
    have aux (x y : Space d) :
        inner ℝ x (ν (closest ν x)) - inner ℝ y (ν (closest ν y)) ≤ dist x y := by
      rw [dist_eq_norm]
      exact (sub_le_sub_left (closest_ge ν y (closest ν x)) _).trans (slab_dist (hu _) x y)
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    have hh := aux y x
    rw [dist_comm] at hh
    constructor <;> linarith [aux x y]
  have hm (x) : x ∈ body ν b ↔ 0 < cutoff ν b x := by
    simp only [cutoff, lt_min_iff, zero_lt_one, true_and, lt_max_iff, lt_self_iff_false,
      or_false, sub_pos]
    exact ⟨fun h => h _, fun h k => (closest_ge ν x k).trans_lt h⟩
  refine ⟨(hl.max_const 0).const_min 1, fun x => ⟨le_min zero_le_one (le_max_right _ _),
    min_le_left _ _⟩, hm, fun x h1 h2 => ⟨(hm x).mpr h1, ?_⟩, hb,
    (body_open ν b).measurableSet.diff (body_open ν (b-1)).measurableSet, sdiff_subset⟩
  intro h
  exact h2.not_ge (le_min le_rfl (le_max_of_le_left (by linarith [h (closest ν x)])))

end

abbrev Frame (d : Dim) := Space d ≃ₗᵢ[ℝ] Space d
abbrev Index (d : Dim) (m : ℕ) := Fin m × (Fin d.toNat → ℤ)

def grid (U : Fin m → Frame d) (b s : ℝ) (a : Index d m) : Tile d :=
  ⟨U a.1 (WithLp.toLp 2 fun j => if j = firstAxis d then b else 2*s*(a.2 j : ℝ)), U a.1⟩

lemma frames (hu : ∀ k, ‖ν k‖ = 1) :
    ∃ U : Fin m → Frame d, ∀ k x, (U k).symm x (firstAxis d) = inner ℝ x (ν k) := by
  let _ : NeZero d.toNat := ⟨by cases d <;> decide⟩
  choose U h using fun k => OptimalBalls.exists_frame (hu k)
  refine ⟨U, fun k x => ?_⟩
  rw [← h k, ← (U k).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  simp [EuclideanSpace.inner_single_right, show firstAxis d = 0 from Fin.ext rfl]

variable {U : Fin m → Frame d}

def Normal (U : Fin m → Frame d) (ν : Fin m → Space d) :=
  ∀ k x, (U k).symm x (firstAxis d) = inner ℝ x (ν k)

lemma grid_coord (hU : Normal U ν) (a : Index d m) (x : Space d) (j : Fin d.toNat) :
    (grid U b s a).coord x j = if j = firstAxis d then inner ℝ x (ν a.1) - b
      else (U a.1).symm x j - 2*s*(a.2 j : ℝ) := by
  simp only [Tile.coord, grid, map_sub, LinearIsometryEquiv.symm_apply_apply, PiLp.sub_apply]
  by_cases h : j = firstAxis d
  · subst j
    simp [hU a.1 x]
  simp [h]

def Safe (ν : Fin m → Space d) (U : Fin m → Frame d) (b s : ℝ) (a : Index d m) :=
  a.2 (firstAxis d) = 0 ∧
  ∀ x ∈ (grid U b s a).box s, ∀ l, l ≠ a.1 → inner ℝ x (ν l) < b-s

lemma on_face (hU : Normal U ν) {a : Index d m} (ha : Safe ν U b s a)
    {x} (hx : x ∈ (grid U b s a).box s) (l : Fin m) (hl : l ≠ a.1) :
    inner ℝ x (ν l) < inner ℝ x (ν a.1) := by
  have hh := hx (firstAxis d)
  rw [grid_coord hU, ite_eq_left rfl] at hh
  linarith [(abs_lt.mp hh).1, ha.2 x hx l hl]

private lemma same_index {z w : ℤ} (hs : 1 ≤ s) {x : ℝ}
    (hz : |x - 2*s*(z:ℝ)| < s) (hw : |x - 2*s*(w:ℝ)| < s) : z = w := by
  by_contra hn
  have hzw : (1:ℝ) ≤ |(z:ℝ)-w| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  have h : 2*s ≤ 2*s*|(z:ℝ)-w| := le_mul_of_one_le_right (by linarith) hzw
  rw [← abs_of_pos (by linarith : 0 < 2*s), ← abs_mul] at h
  rw [abs_of_pos (by linarith : 0 < 2*s)] at h
  rcases le_abs.mp h with h|h <;>
    linarith [(abs_lt.mp hz).1, (abs_lt.mp hz).2, (abs_lt.mp hw).1, (abs_lt.mp hw).2]

lemma safe_fits [Nonempty (Fin m)] {ι : Type} (hs : 1 ≤ s) (hU : Normal U ν)
    {a : ι → Index d m} (hinj : Function.Injective a) (ha : ∀ i, Safe ν U b s (a i)) :
    Fits s (fun i => grid U b s (a i)) (cutoff ν b) := by
  constructor
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hk : (a i).1 = (a j).1 := by
      by_contra hn
      exact (on_face hU (ha i) hi _ (Ne.symm hn)).not_ge (on_face hU (ha j) hj _ hn).le
    apply hij
    apply hinj
    refine Prod.ext hk (funext fun r => ?_)
    by_cases hr : r = firstAxis d
    · subst r
      exact (ha i).1.trans (ha j).1.symm
    have h1 := hi r
    have h2 := hj r
    rw [grid_coord hU, ite_eq_right hr, hk] at h1
    rw [grid_coord hU, ite_eq_right hr] at h2
    exact same_index hs h1 h2
  · intro i x hx
    have he : closest ν x = (a i).1 := by
      by_contra hn
      exact (on_face hU (ha i) hx _ hn).not_ge (closest_ge ν x _)
    rw [cutoff, he, wall, grid_coord hU, ite_eq_left rfl, neg_sub]

lemma coord_ae (U : Frame d) (j : Fin d.toNat) (t : ℝ) :
    ∀ᵐ x ∂volume, U.symm x j ≠ t := by
  let q : Tile d := ⟨0,U⟩
  let a : Fin d.toNat → Set ℝ := fun i => if i = j then {t} else univ
  have ha (i) : MeasurableSet (a i) := by unfold a; split <;> simp
  have he : {x | U.symm x j = t} = {x | ∀ i, q.coord x i ∈ a i} := by
    ext x
    simp [q, Tile.coord, a]
  have hh : volume {x | U.symm x j = t} = 0 := by
    rw [he, q.volume_rect _ ha]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a])
  simpa [ae_iff] using hh

private lemma rounding (hs : 1 ≤ s) {y : ℝ} (he : ∀ z : ℤ, y ≠ 2*s*z - s) :
    ∃ z : ℤ, |y - 2*s*z| < s := by
  let z := ⌊(y+s)/(2*s)⌋
  have hp : 0 < 2*s := by linarith
  have h1 : (z:ℝ) * (2*s) ≤ y+s := (le_div_iff₀ hp).mp (Int.floor_le _)
  have h2 : y+s < ((z:ℝ)+1)*(2*s) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨z, abs_lt.mpr ⟨lt_of_le_of_ne (by linarith) ?_, by linarith⟩⟩
  intro h
  exact he z (by linarith)

lemma tile_radius (hs : 1 ≤ s) {q : Tile d} {x : Space d} (hx : x ∈ q.box s) :
    ‖x-q.p‖ ≤ √(d.toNat : ℝ)*s := by
  have hn : ‖q.coord x‖ = ‖x-q.p‖ := q.U.symm.norm_map _
  rw [← hn, EuclideanSpace.norm_eq, ← Real.sqrt_sq (show 0 ≤ s by linarith),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d.toNat, s^2 := Finset.sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i).le _
    _ = _ := by simp

def margin (d : Dim) (s : ℝ) := s + 2*√(d.toNat : ℝ)*s

lemma safe_of_far (hs : 1 ≤ s) (hu : ∀ k, ‖ν k‖ = 1)
    {a : Index d m} {x : Space d} (hz : a.2 (firstAxis d) = 0)
    (hx : x ∈ (grid U b s a).box s)
    (hfar : ∀ l, l ≠ a.1 → inner ℝ x (ν l) < b - margin d s) : Safe ν U b s a := by
  refine ⟨hz, fun y hy l hl => ?_⟩
  have hxy : ‖y-x‖ ≤ ‖y-(grid U b s a).p‖ + ‖x-(grid U b s a).p‖ := by
    simpa [dist_eq_norm] using dist_triangle_right y x (grid U b s a).p
  have hr := hfar l hl
  unfold margin at hr
  linarith [tile_radius hs hx, tile_radius hs hy, slab_dist (hu l) y x]

private lemma grid_bound (hs : 1 ≤ s) (hU : Normal U ν) {B : ℝ} (hB : 0 ≤ B)
    {x : Space d} {a : Index d m} (hx : ‖x‖ ≤ B) (ha : a.2 (firstAxis d) = 0)
    (hbox : x ∈ (grid U b s a).box s) (j : Fin d.toNat) :
    a.2 j ∈ Finset.Icc (-⌈B+s⌉) ⌈B+s⌉ := by
  have hnorm : |(U a.1).symm x j| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (((U a.1).symm.norm_map x).le.trans hx)
  have hz : |(a.2 j : ℝ)| ≤ B+s := by
    by_cases hj : j = firstAxis d
    · rw [hj,ha,Int.cast_zero,abs_zero]
      linarith
    have hm := hbox j
    rw [grid_coord hU,ite_eq_right hj] at hm
    have hl : |(a.2 j : ℝ)| ≤ 2*s*|(a.2 j : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    refine hl.trans ?_
    rw [← abs_of_pos (by linarith : 0 < 2*s), ← abs_mul, abs_le]
    constructor <;> linarith [(abs_le.mp hnorm).1, (abs_le.mp hnorm).2,
      (abs_lt.mp hm).1, (abs_lt.mp hm).2]
  have hzz : |a.2 j| ≤ ⌈B+s⌉ := by exact_mod_cast hz.trans (Int.le_ceil (B+s))
  exact Finset.mem_Icc.mpr (abs_le.mp hzz)

/-- Take the entire finite grid whose boxes are separated from competing
faces. Away from two nearby planes, coordinate rounding gives a tile. -/
theorem grid_cover [Nonempty (Fin m)] (hu : ∀ k, ‖ν k‖ = 1) (hs : 1 ≤ s)
    (hb : Bornology.IsBounded (body ν b)) :
    ∃ (n : ℕ) (q : Fin n → Tile d), Fits s q (cutoff ν b) ∧
    ∀ᵐ x ∂volume, x ∈ shell ν b \ covered s q →
      ∃ k l, k ≠ l ∧ b - 1 ≤ inner ℝ x (ν k) ∧ b - margin d s ≤ inner ℝ x (ν l) := by
  obtain ⟨U,hU'⟩ := frames hu
  have hU : Normal U ν := hU'
  obtain ⟨r,hr⟩ := hb.subset_closedBall (0 : Space d)
  let B := max r 0
  let Z : Finset (Fin d.toNat → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-⌈B+s⌉) ⌈B+s⌉
  let T := (Finset.univ ×ˢ Z).filter (Safe ν U b s)
  let a (i : Fin T.card) := (T.equivFin.symm i).val
  have ha (i) : a i ∈ T := (T.equivFin.symm i).property
  refine ⟨T.card, fun i => grid U b s (a i), safe_fits hs hU
    (Subtype.val_injective.comp T.equivFin.symm.injective)
    (fun i => (Finset.mem_filter.mp (ha i)).2), ?_⟩
  have h1 : ∀ᵐ x ∂volume, ∀ k, (U k).symm x (firstAxis d) ≠ b-1 :=
    ae_all_iff.mpr fun k => coord_ae (U k) _ _
  have h2 : ∀ᵐ x ∂volume, ∀ k j, ∀ z : ℤ, (U k).symm x j ≠ 2*s*z - s :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => ae_all_iff.mpr fun z => coord_ae (U k) j _
  filter_upwards [h1,h2] with x h1x h2x
  rintro ⟨⟨hx,hinner⟩,hout⟩
  have hk : ∃ k, b-1 ≤ inner ℝ x (ν k) := by
    by_contra! hn
    exact hinner hn
  obtain ⟨k,hk⟩ := hk
  by_contra! hn
  choose w hw using fun j => rounding hs (h2x k j)
  let z : Fin d.toNat → ℤ := fun j => if j = firstAxis d then 0 else w j
  have hz : z (firstAxis d) = 0 := by simp [z]
  have hbox : x ∈ (grid U b s (k,z)).box s := by
    intro j
    rw [grid_coord hU]
    by_cases hj : j = firstAxis d
    · rw [ite_eq_left hj]
      have hne := h1x k
      rw [hU k x] at hne
      change |inner ℝ x (ν k) - b| < s
      exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hk (Ne.symm hne)], by linarith [hx k]⟩
    simpa [z,hj] using hw j
  have hsaf : Safe ν U b s (k,z) :=
    safe_of_far hs hu hz hbox fun l hl => hn k l (Ne.symm hl) hk
  have hxB : ‖x‖ ≤ B := (mem_closedBall_zero_iff.mp (hr hx)).trans (le_max_left _ _)
  have ht : (k,z) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr
      (grid_bound hs hU (le_max_right _ _) hxB hz hbox)⟩, hsaf⟩
  apply hout
  refine mem_iUnion.mpr ⟨T.equivFin ⟨(k,z),ht⟩, ?_⟩
  simpa [a] using hbox

end Faces
end RoundDrop
