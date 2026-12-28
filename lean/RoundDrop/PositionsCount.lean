-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsTests
public import RoundDrop.SmallErrors

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

variable {ζ η : ℝ} {N : ℕ}

def count {V : Type} [DecidableEq V] (A X : Finset V) : ℝ := (X ∩ A).card

/-- Open finite CAR input. This is a single number test on the signed
readout. The frame consists of eigenvectors of the truncated correlation
matrix extended by zero, so its occupation is unchanged by truncation. -/
def FrameDeviation (d : Dim) : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ (s : Sample) (u : Label d j s) (Ω : Finset (Sites d s))
    (F : Frame (u.kernel Ω) j) (A : Finset (Sites d s)) (η : ℝ), 0 < η →
    ∀ k : ℕ, 1 ≤ k →
    Real.sqrt (chance u (fun X => η*j ≤ |count A X - traceOn F A|)) ≤
      Real.sqrt (F.loss / k) + (2*k + 2*Real.sqrt ((j:ℝ)*(k+1))) / (η*j)

def aim (d : Dim) (s : Sample) (j : ℕ) (c z : Space d) (t : ℝ) :=
  rhoStarConst d / s.R d ^ d.toNat * (periodic d (side s)).vol.real
    (torusBall s c (stretch d j * radius d * s.R d) ∩ torusBall s z t)

/-- The geometric comparison is purely deterministic. Its tests
are arbitrary subsets of the finite lattice. Its reference measures are
those of unions of mesh cells in a fixed Euclidean ball. -/
structure Bracketing (d : Dim) (j N : ℕ) (l : Period) (s : Sample) (y : Space d) (η : ℝ)
    (A : Fin N → Finset (Sites d s)) : Prop where
  bounds : ∀ z : Space d, ∀ t : ℝ, 0 < t →
    let c := Trial.rate l s • y
    ∃ a b : Fin N,
      (∀ X : Finset (Sites d s), X.card = j →
        (∀ x ∈ X, sitePoint d s x ∈ torusBall s c ((1+η)*(stretch d j * radius d * s.R d))) →
        count (A a) X ≤ numberIn d s X (torusBall s z t) ∧
        numberIn d s X (torusBall s z t) ≤ count (A b) X) ∧
      aim d s j c z t - η*j ≤ reference d l j s y (A a) ∧
      reference d l j s y (A b) ≤ aim d s j c z t + η*j

/-- The periodic mesh lemma proved in PositionsResult. The size of the
family is fixed before the particle number. -/
def MeshBrackets (d : Dim) (C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∃ N : ℕ, ∀ᶠ j in atTop,
    ∀ l : Period, spanScale d C j ≤ l.val →
    ∀ (t : ℕ → Sample), Scaling d t (𝓝 l.val) →
    (∀ n, spanScale d C j ≤ (t n).ratio d) → ∀ y : Space d, ∀ᶠ n in atTop,
      ∃ A, Bracketing d j N l (t n) y η A

lemma chance_bound (u : Label d j s) (inside yes : Finset (Sites d s) → Prop)
    (fail : Fin N → Finset (Sites d s) → Prop)
    (h : ∀ X, inside X → (∀ i, ¬fail i X) → yes X) :
    chance u inside ≤ chance u yes + ∑ i, chance u (fail i) := by
  classical
  have he : (∑ i, chance u (fail i)) =
      mean (weightsOf u) (fun X => ∑ i, if fail i X then 1 else 0) := by
    simp only [chance,mean,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he,chance,chance,← mean_add]
  apply (weightsOf_sum u).mono
  intro X
  have hp (i) : 0 ≤ (if fail i X then (1:ℝ) else 0) := by split <;> norm_num
  have hu := Finset.sum_nonneg (s := Finset.univ) fun i _ => hp i
  by_cases hy : yes X
  · rw [ite_eq_left hy]
    split <;> linarith
  rw [ite_eq_right hy,zero_add]
  split
  · rename_i hi
    have hf : ∃ i, fail i X := by by_contra! hn; exact hy (h X hi hn)
    obtain ⟨i,hi'⟩ := hf
    exact (ite_eq_left hi').symm.trans_le (Finset.single_le_sum (fun a _ => hp a)
      (Finset.mem_univ i))
  exact hu

namespace Path
variable {p : Path d j l} {n : ℕ} {y : Space d}

lemma good_of_counts (hρ : 0 < rhoStarConst d) (hj : 1 ≤ j)
    (hη : 0 < η) (hz : 4*η ≤ ζ) {A : Fin N → Finset (Sites d (p.t n))}
    (hB : Bracketing d j N l (p.t n) y η A) (X : Finset (Sites d (p.t n)))
    (hi : p.inside η y n X)
    (ha : ∀ i, |count (A i) X - reference d l j (p.t n) y (A i)| ≤ 3*η*j) :
    Good d (p.t n) j ζ X := by
  refine ⟨hi.1,p.center y n,fun x hx => ?_,fun z t ht => ?_⟩
  · have hr := mul_pos (mul_pos (stretch_pos d hj) (radius_pos hρ)) ((p.t n).R_pos d)
    exact Set.image_mono (Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_right (by linarith : 1+η ≤ 1+ζ) hr.le)) (hi.2 x hx)
  obtain ⟨a,b,hh,hlo,hhi⟩ := hB.bounds z t ht
  obtain ⟨hl,hu⟩ := hh X hi.1 hi.2
  change |numberIn d (p.t n) X (torusBall (p.t n) z t) -
    aim d (p.t n) j (Trial.rate l (p.t n) • y) z t| ≤ ζ*j
  have he := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg j)
  exact abs_le.mpr ⟨by linarith only [he,hl,hlo,(abs_le.mp (ha a)).1],
    by linarith only [he,hu,hhi,(abs_le.mp (ha b)).2]⟩

lemma success_of_frame (hρ : 0 < rhoStarConst d) (hj : 1 ≤ j)
    (hη : 0 < η) (hz : 4*η ≤ ζ)
    {A : Fin N → Finset (Sites d (p.t n))} (hB : Bracketing d j N l (p.t n) y η A)
    (F : p.Basis n) (hi : 1 - ζ/4 ≤ chance (p.u n) (p.inside η y n))
    (ht : ∀ B, |traceOn F B - reference d l j (p.t n) y B| ≤ 2*η*j)
    {τ : ℝ} (hτ : N * τ ≤ ζ/4)
    (hf : ∀ B, chance (p.u n) (fun X => η*j ≤ |count B X - traceOn F B|) ≤ τ) :
    1 - ζ/2 ≤ p.success ζ n := by
  let fail := fun i X => η*j ≤ |count (A i) X - traceOn F (A i)|
  have h := chance_bound (p.u n) (p.inside η y n) (Good d (p.t n) j ζ) fail (by
    intro X hx hX
    refine good_of_counts hρ hj hη hz hB X hx (fun i => ?_)
    have hle := (abs_sub_le (count (A i) X) (traceOn F (A i))
      (reference d l j (p.t n) y (A i))).trans
        (add_le_add (lt_of_not_ge (hX i)).le (ht (A i)))
    exact hle.trans_eq (by ring))
  have hh : (∑ i, chance (p.u n) (fail i)) ≤ N * τ := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf (A i))
  unfold success
  linarith only [h,hi,hh,hτ]

end Path

end RoundDrop.Positions
