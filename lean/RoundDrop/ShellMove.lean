-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ShellArea

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open Metric
open Splice (rim buffer)
open Blowup (rad coord_le_rad)
namespace Shell

variable {d : Dim} {Q : Window d} {w t : ℝ} {x : Space d}

abbrev Directions (d : Dim) := Fin d.toNat → Fin 3

def direction (Q : Window d) (v : Directions d) : Space d :=
  Q.U (WithLp.toLp 2 fun i => if v i = 0 then (0:ℝ) else if v i = 1 then 1 else -1)

lemma step_norm (Q : Window d) (v : Directions d) : ‖direction Q v‖ ≤ 2 := by
  rw [direction,LinearIsometryEquiv.norm_map,← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_card_nsmul _ _ (1:ℝ) (fun i _ => ?_)).trans ?_
  · simp only [WithLp.ofLp_toLp]
    split_ifs <;> norm_num
  · cases d <;> norm_num [Dim.toNat]

def inward (Q : Window d) (x : Space d) : Directions d := fun i =>
  if Q.s/2 ≤ Q.coord x i then 2 else if Q.coord x i ≤ -Q.s/2 then 1 else 0

lemma shifted (Q : Window d) (x : Space d) (t : ℝ) (i : Fin d.toNat) :
    Q.coord (x + t • direction Q (inward Q x)) i =
      Q.coord x i + t * (if Q.s/2 ≤ Q.coord x i then -1 else if Q.coord x i ≤ -Q.s/2 then 1 else 0) := by
  rw [Window.coord,show x + t • direction Q (inward Q x) - Q.z =
    x - Q.z + t • direction Q (inward Q x) by abel,map_add,map_smul]
  simp only [direction,LinearIsometryEquiv.symm_apply_apply,PiLp.add_apply,PiLp.smul_apply]
  change Q.coord x i + t * (if inward Q x i = 0 then (0:ℝ) else if inward Q x i = 1 then 1 else -1) = _
  by_cases h : Q.s/2 ≤ Q.coord x i
  · norm_num [inward,h]
  by_cases h' : Q.coord x i ≤ -Q.s/2 <;> norm_num [inward,h,h']

lemma same_target (e : Exterior) (hp : 0 ≤ t) (ht : t < Q.s/2) (x : Space d) :
    x + t • direction Q (inward Q x) ∈ Q.target e ↔ x ∈ Q.target e := by
  cases e with
  | full => simp [Window.target]
  | empty => simp [Window.target]
  | half =>
    simp only [Window.target,Set.mem_ofPred_eq,Window.height,shifted]
    split_ifs <;> constructor <;> intro <;> linarith

lemma travel (hx : x ∈ rim Q) (hp : 0 ≤ t) (ht : t < Q.s/2) :
    Q.depth (x + t • direction Q (inward Q x)) = Q.depth x + t := by
  have : Nonempty (Fin d.toNat) := ⟨firstAxis d⟩
  have hh := hx.2
  rw [depth] at hh
  have he : rad Q (x + t • direction Q (inward Q x)) ≤ rad Q x - t := by
    apply ciSup_le
    intro i
    rw [shifted]
    obtain ⟨hl,hu⟩ := abs_le.mp (coord_le_rad Q x i)
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |Q.coord x i|)
  change |Q.coord x i| = rad Q x at hi
  have hv : |Q.coord x i| ≤ |Q.coord (x + t • direction Q (inward Q x)) i| + t := by
    rw [shifted]
    have hg := abs_sub_abs_le_abs_sub (Q.coord x i) (Q.coord (x + t • direction Q (inward Q x)) i)
    rw [shifted] at hg
    split_ifs at hg ⊢ <;> simp only [mul_neg, mul_one, mul_zero, add_zero, sub_self, abs_zero,
      sub_add_cancel_left, neg_neg, abs_neg, abs_of_nonneg hp] at hg ⊢ <;> linarith
  rw [depth,depth]
  linarith [coord_le_rad Q (x + t • direction Q (inward Q x)) i]

lemma near_band (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) {x : Space d} (hx : x ∈ rim Q) :
    ∃ y ∈ Q.band w, dist x y ≤ 4 := by
  let v := direction Q (inward Q x)
  have he := travel hx (t := 2) (by norm_num) (by linarith [room hw hs])
  refine ⟨x + (2:ℝ) • v,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
  rw [dist_self_add_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left (step_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

lemma buffer_near (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) :
    buffer Q w ⊆ cthickening (10*w) (Q.band w) := by
  intro x hx
  rcases le_or_gt (Q.depth x) 0 with h|h
  · obtain ⟨y,hy,hd⟩ := near_band hw hs (x := x) ⟨hx.1,h⟩
    exact mem_cthickening_of_dist_le _ _ _ _ hy (by linarith)
  exact mem_cthickening_of_dist_le x x _ _ ⟨h,by linarith [hx.2]⟩ (by rw [dist_self];linarith)

end Shell

end RoundDrop
