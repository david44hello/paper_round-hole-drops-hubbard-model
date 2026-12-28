-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesGrid
public import OptimalBalls.Scaling

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set HubbardSurface.Sec1
open scoped Classical

variable {d : Dim} {m : ℕ} {ν : Fin m → Space d} {s b L : ℝ}

lemma body_scale (hL : 0 < L) (ν : Fin m → Space d) (b : ℝ) :
    body ν (L*b) = OptimalBalls.dilate L (body ν b) := by
  ext x
  simp only [body, OptimalBalls.dilate, OptimalBalls.poly, mem_ofPred_eq, real_inner_smul_left,
    inv_mul_lt_iff₀ hL]

lemma body_volume (hL : 0 < L) (ν : Fin m → Space d) (b : ℝ) :
    volume.real (body ν (L*b)) = L^d.toNat * volume.real (body ν b) := by
  rw [body_scale hL, measureReal_def, OptimalBalls.volume_dilate hL,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hL _).le]
  rfl

lemma body_radius (hL : 0 < L) {B : ℝ} (hb : body ν b ⊆ Metric.closedBall 0 B) :
    body ν (L*b) ⊆ Metric.closedBall 0 (L*B) := by
  rw [body_scale hL]
  intro x hx
  have h := mem_closedBall_zero_iff.mp (hb (show L⁻¹ • x ∈ body ν b from hx))
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le] at h
  exact mem_closedBall_zero_iff.mpr ((inv_mul_le_iff₀ hL).mp h)

lemma bounded_scale (hL : 0 < L) (hb : Bornology.IsBounded (body ν b)) :
    Bornology.IsBounded (body ν (L*b)) := by
  obtain ⟨B,hB⟩ := hb.subset_closedBall 0
  exact Metric.isBounded_closedBall.subset (body_radius hL hB)

/-- Tangential polytope rescaled to the prescribed bulk mass. -/
structure Poly (d : Dim) where
  m : ℕ
  ν : Fin m → Space d
  unit : ∀ k, ‖ν k‖ = 1
  inj : Function.Injective ν
  r : ℝ
  pos : 0 < r
  bounded : Bornology.IsBounded (body ν r)
  normalized : volume.real (body ν r) = (rhoStarConst d)⁻¹

namespace Poly

variable (P : Poly d)

lemma has_face : Nonempty (Fin P.m) := by
  by_contra hn
  obtain ⟨B,hB⟩ := P.bounded.subset_closedBall 0
  let x : Space d := EuclideanSpace.single (firstAxis d) (B+1)
  have hx : x ∈ body P.ν P.r := fun k => (hn ⟨k⟩).elim
  have hh := (PiLp.norm_apply_le x (firstAxis d)).trans (mem_closedBall_zero_iff.mp (hB hx))
  simp [x, Real.norm_eq_abs] at hh
  linarith [(abs_le.mp hh).2]

def surface := (d.toNat:ℝ) * P.r⁻¹ * (rhoStarConst d)⁻¹
def shellError := 3 * (P.r⁻¹)^2 * (rhoStarConst d)⁻¹

lemma surface_pos : 0 < P.surface := by
  have hd : 0 < d.toNat := by cases d <;> decide
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hd) (inv_pos.mpr P.pos))
    (inv_pos.mpr (rhoStarConst_pos d))

lemma mass (hL : 0 < L) :
    rhoStarConst d * volume.real (body P.ν (L*P.r)) = L^d.toNat := by
  rw [body_volume hL, P.normalized, mul_left_comm, mul_inv_cancel₀ (rhoStarConst_pos d).ne',
    mul_one]

private lemma binomial (d : Dim) {t : ℝ} (ht : 0 < t) (h : t < L) :
    |(L^d.toNat - (L-t)^d.toNat) - d.toNat*t*L^(d.toNat-1)| ≤ 3*t^2*L^(d.toNat-2) := by
  cases d <;> norm_num [Dim.toNat, abs_le] <;>
    constructor <;> nlinarith [mul_pos (sq_pos_of_pos ht) (sub_pos.mpr h),
      pow_pos ht 3, mul_pos (sq_pos_of_pos ht) (ht.trans h)]

/-- The inner parallel body is homothetic. Its volume difference gives the
face area to within an explicit error of codimension two. -/
lemma shell_volume (h : P.r⁻¹ < L) :
    |volume.real (shell P.ν (L*P.r)) - P.surface*L^(d.toNat-1)| ≤
      P.shellError*L^(d.toNat-2) := by
  have hL := (inv_pos.mpr P.pos).trans h
  have hs : body P.ν (L*P.r-1) ⊆ body P.ν (L*P.r) :=
    fun _ hx k => (hx k).trans (sub_lt_self _ zero_lt_one)
  rw [shell, measureReal_sdiff hs (body_open _ _).measurableSet
    (bounded_scale hL P.bounded).measure_lt_top.ne, body_volume hL,
    show L*P.r - 1 = (L-P.r⁻¹)*P.r by rw [sub_mul, inv_mul_cancel₀ P.pos.ne'],
    body_volume (sub_pos.mpr h), P.normalized, surface, shellError]
  have hp := (inv_pos.mpr (rhoStarConst_pos d)).le
  convert mul_le_mul_of_nonneg_right (binomial d (inv_pos.mpr P.pos) h) hp using 1
  · rw [← abs_of_nonneg hp, ← abs_mul, abs_of_nonneg hp]
    congr 1
    ring
  · ring

private def edge (P : Poly d) (D B L : ℝ) (a : Fin P.m × Fin P.m) :=
  {x : Space d | ‖x‖ ≤ L*B ∧ |inner ℝ x (P.ν a.1) - L*P.r| ≤ D ∧
    |inner ℝ x (P.ν a.2) - L*P.r| ≤ D}

private def pairs (P : Poly d) := Finset.univ.filter fun a : Fin P.m × Fin P.m =>
  P.ν a.1 ≠ P.ν a.2 ∧ P.ν a.1 ≠ -P.ν a.2

private lemma edge_bound (D B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      volume.real (⋃ a ∈ P.pairs, P.edge D B L a) ≤ C * L^(d.toNat-2) := by
  have aux (a : Fin P.m × Fin P.m) : ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, 1 ≤ L → a ∈ P.pairs →
        volume.real (P.edge D B L a) ≤ C * L^(d.toNat-2) := by
    by_cases ha : a ∈ P.pairs
    · obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨C,hC,h⟩ := OptimalBalls.two_slabs (by cases d <;> decide)
        (P.unit a.1) (P.unit a.2) h1 h2 D
      refine ⟨C * B^(d.toNat-2), mul_pos hC (pow_pos (by linarith) _), fun L hL _ => ?_⟩
      refine (h (L*B) (one_le_mul_of_one_le_of_one_le hL hB) (L*P.r) (L*P.r)).trans_eq ?_
      rw [mul_pow]
      ring
    exact ⟨1,one_pos,fun _ _ ha' => (ha ha').elim⟩
  choose C hC he using aux
  have h0 : 0 ≤ ∑ a ∈ P.pairs, C a := Finset.sum_nonneg fun a _ => (hC a).le
  refine ⟨(∑ a ∈ P.pairs, C a)+1, by linarith, fun L hL => ?_⟩
  refine (measureReal_biUnion_finset_le P.pairs (P.edge D B L)).trans ?_
  refine (Finset.sum_le_sum fun a ha => he a L hL ha).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)

/-- The uncovered unit shell has only edge order. Opposite parallel faces
cannot both occur in the fixed-width strip for large dilations. -/
theorem tiling [Nonempty (Fin P.m)] (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∃ (n : ℕ) (q : Fin n → Tile d),
      Fits s q (cutoff P.ν (L*P.r)) ∧
      volume.real (shell P.ν (L*P.r) \ covered s q) ≤ C * L^(d.toNat-2) := by
  obtain ⟨r,hr⟩ := P.bounded.subset_closedBall 0
  let B := max r 1
  have hB : body P.ν P.r ⊆ Metric.closedBall 0 B :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let D := margin d s
  have hD : 1 ≤ D := hs.trans (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)))
  obtain ⟨C,hC,he⟩ := P.edge_bound D B (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (D/P.r)] with L hL hbig
  have hp := zero_lt_one.trans_le hL
  have hbound := body_radius hp hB
  obtain ⟨n,q,hf,ha⟩ := grid_cover P.unit hs (bounded_scale hp P.bounded)
  refine ⟨n,q,hf, le_trans ?_ (he L hL)⟩
  have hfin : volume (⋃ a ∈ P.pairs, P.edge D B L a) ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_
      (measure_closedBall_lt_top (x := (0:Space d)) (r := L*B)).ne
    exact iUnion₂_subset fun _ _ _ hx => mem_closedBall_zero_iff.mpr hx.1
  apply ENNReal.toReal_mono hfin
  apply measure_mono_ae
  filter_upwards [ha] with x hx
  intro hm
  obtain ⟨k,l,hkl,hk,hl⟩ := hx hm
  have hne : P.ν k ≠ -P.ν l := by
    intro h
    rw [h, inner_neg_right] at hk
    linarith [(div_lt_iff₀ P.pos).mp hbig, show L*P.r - D ≤ inner ℝ x (P.ν l) from hl]
  refine mem_iUnion₂.mpr ⟨(k,l), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    P.inj.ne hkl, hne⟩, mem_closedBall_zero_iff.mp (hbound hm.1.1), ?_, ?_⟩
  · change |inner ℝ x (P.ν k) - L*P.r| ≤ D
    rw [abs_le]
    constructor <;> linarith [hm.1.1 k]
  · change |inner ℝ x (P.ν l) - L*P.r| ≤ D
    change L*P.r - D ≤ inner ℝ x (P.ν l) at hl
    rw [abs_le]
    constructor <;> linarith [hm.1.1 l]

end Poly
end Faces
end RoundDrop
