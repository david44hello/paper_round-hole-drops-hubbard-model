-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.CompletedBase

@[expose] public section
noncomputable section
namespace RoundDrop.Completed

open RoundDrop.Faces

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

open Set

variable {s b : ℝ} {m : ℕ}

abbrev Index (d : Dim) (m : ℕ) := Fin d.toNat → Fin m

def position (s : ℝ) (i : Fin m) := (2 * (i.val:ℝ) + 2) * s

def centers (d : Dim) (m : ℕ) (s b : ℝ) (i : Index d m) : Space d :=
  WithLp.toLp 2 (fun k => if b = 0 then position s (i k) else -position s (i k))

def tiles (d : Dim) (m : ℕ) (s b : ℝ) (i : Index d m) : Tile d :=
  ⟨centers d m s b i, LinearIsometryEquiv.refl ℝ _⟩

lemma tile_coord (i : Index d m) (x : Space d) (k : Fin d.toNat) :
    (tiles d m s b i).coord x k =
      x k - if b = 0 then position s (i k) else -position s (i k) := rfl

lemma position_gap (hs : 1 ≤ s) {i j : Fin m} (h : i < j) :
    position s i + 2*s ≤ position s j := by
  have he : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold position
  nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ s by linarith)]

lemma position_range (hs : 1 ≤ s) (i : Fin m) :
    2*s ≤ position s i ∧ position s i ≤ 2*s*m := by
  have hi : (i.val:ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast (show i.val + 1 ≤ m from i.isLt)
  have h₀ : 0 ≤ s := by linarith
  unfold position
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) h₀]
  · nlinarith [mul_le_mul_of_nonneg_right hi h₀]

/-- The copies all lie strictly on the same side of the wall. -/
structure Packing {ι : Type} (q : ι → Tile d) (s b R : ℝ) : Prop where
  disjoint : Pairwise fun i k => Disjoint ((q i).box s) ((q k).box s)
  flat : ∀ i, ∀ x ∈ (q i).box s, wall x = b
  room : ∃ K : Set (Space d), IsCompact K ∧ covered s q ⊆ K ∧
    K ⊆ OptimalBalls.cube d.toNat R

lemma separate (d : Dim) (m : ℕ) (hs : 1 ≤ s) (b : ℝ) :
    Pairwise fun i k => Disjoint ((tiles d m s b i).box s) ((tiles d m s b k).box s) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply h
  funext k
  have h₁ : |(tiles d m s b i).coord x k| < s := hx k
  have h₂ : |(tiles d m s b j).coord x k| < s := hy k
  rw [tile_coord,abs_lt] at h₁ h₂
  rcases lt_trichotomy (i k) (j k) with hl|he|hg
  · have ht := position_gap hs hl
    split_ifs at h₁ h₂ <;> linarith
  · exact he
  · have ht := position_gap hs hg
    split_ifs at h₁ h₂ <;> linarith

theorem packed (d : Dim) (hs : 1 ≤ s) (hm : 1 ≤ m) (hb : b = 0 ∨ b = 1) :
    Packing (tiles d m s b) s b (4*s*m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨separate _ _ hs _, ?_, ?_⟩
  · intro i x hx
    have hi : |(tiles d m s b i).coord x (firstAxis d)| < s := hx _
    rw [tile_coord,abs_lt] at hi
    have hl := (position_range hs (i (firstAxis d))).1
    unfold wall
    rcases hb with rfl|rfl
    · rw [ite_eq_left rfl] at hi
      rw [max_eq_right (by linarith), min_eq_right zero_le_one]
    · rw [ite_eq_right one_ne_zero] at hi
      exact min_eq_left (le_max_of_le_left (by linarith))
  · have hs' : 0 < s := by linarith
    have hm0 : (0:ℝ) < m := by linarith
    refine ⟨_, compact_cube (by positivity : 0 < 3*s*m), ?_, ?_⟩
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      intro k
      have hu : |(tiles d m s b i).coord x k| < s := hi k
      rw [tile_coord,abs_lt] at hu
      have ⟨hl,hr⟩ := position_range hs (i k)
      have ht := mul_le_mul_of_nonneg_left hm' hs'.le
      rw [abs_le]
      split_ifs at hu <;> constructor <;> linarith
    · exact fun x hx k => (hx k).trans_lt (by nlinarith [mul_pos hs' hm0])

end RoundDrop.Completed
