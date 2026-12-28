-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupShell
public import RoundDrop.BlowupGlobal

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable {j : ℕ} {Q : Window d} {b y : Space d} {δ w t : ℝ}

def slab (Q : Window d) (δ : ℝ) :=
  {x | ∀ i, |Q.coord x i| ≤ if i = firstAxis d then δ^2 * Q.s else Q.s}

lemma slab_volume (Q : Window d) (hs : 0 < Q.s) (δ : ℝ) :
    volume (slab Q δ) = ENNReal.ofReal ((2 * δ^2 * Q.s) * (2*Q.s)^(d.toNat-1)) := by
  let a (i : Fin d.toNat) := if i = firstAxis d then δ^2 * Q.s else Q.s
  let J (i : Fin d.toNat) := Set.Icc (-a i) (a i)
  have hc : MeasurePreserving Q.coord volume volume :=
    Q.U.symm.measurePreserving.comp (measurePreserving_sub_right volume Q.z)
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d.toNat)).comp hc
  have he : slab Q δ = ((MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm ∘ Q.coord) ⁻¹'
      (Set.univ.pi J) := by
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ_pi, J, Set.mem_Icc]
    exact forall_congr' fun i => abs_le
  have hr : ∀ i ∈ Finset.univ.erase (firstAxis d), volume (J i) = ENNReal.ofReal (2*Q.s) := by
    intro i hi
    simp [J, a, Finset.ne_of_mem_erase hi, Real.volume_Icc, two_mul]
  rw [he, ← Measure.map_apply h.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
    h.map_eq, volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (firstAxis d)),
    Finset.prod_congr rfl hr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*Q.s),
    ENNReal.ofReal_mul (by positivity)]
  simp [a, Real.volume_Icc, show 2 * δ^2 * Q.s = δ^2 * Q.s + δ^2 * Q.s by ring]

def drift (d : Dim) (e : Exterior) (δ s : ℝ) :=
  if e = .half then 8*δ^2*s^d.toNat else 0

/-- In physical coordinates the center moves with the mollifier. -/
def moved (Q : Window d) (j : ℕ) (b y : Space d) : Window d :=
  ⟨stretch d j • (Q.z + y) + b, Q.U, 0⟩

def SmallShift (Q : Window d) (δ : ℝ) (y : Space d) : Prop :=
  ∀ i, |Q.U.symm y i| ≤ δ^2 * Q.s

lemma moved_coord (hj : 1 ≤ j) (Q : Window d) (b y x : Space d) (t : ℝ) (i : Fin d.toNat) :
    (resize (moved Q j b y) t).coord x i =
      stretch d j * (Q.coord (scaledPoint j b x) i - Q.U.symm y i) := by
  have he : x - (stretch d j • (Q.z + y) + b) =
      stretch d j • ((scaledPoint j b x - Q.z) - y) := by
    rw [scaledPoint, smul_sub, smul_sub, smul_inv_smul₀ (stretch_pos d hj).ne', smul_add]
    abel
  simp only [Window.coord, resize, moved, he, map_smul, map_sub, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]

/-- The shifted band is in the original cube and the half-space can
only change sign inside the transverse slab of width 2δ²s. -/
lemma band_location (hj : 1 ≤ j) (hs : 0 < Q.s) (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
    (hy : SmallShift Q δ y) (ht : t < (1-δ)*Q.s*stretch d j)
    {x : Space d} (hx : x ∈ (resize (moved Q j b y) t).band w) :
    scaledPoint j b x ∈ box Q ∧ ∀ e : Exterior,
      scaledPoint j b x ∉ (if e = .half then slab Q δ else ∅) →
      (x ∈ (resize (moved Q j b y) t).target e ↔ scaledPoint j b x ∈ Q.target e) := by
  have hL := stretch_pos d hj
  let z := scaledPoint j b x
  have hz : z ∈ box Q := by
    intro i
    have hh := (coord_le_rad (moved Q j b y) x i).trans_lt
      (show rad (moved Q j b y) x < t from sub_pos.mp hx.1)
    change |(resize (moved Q j b y) t).coord x i| < t at hh
    rw [moved_coord hj, abs_mul, abs_of_pos hL] at hh
    have h' := (mul_lt_mul_iff_right₀ hL).mp ((hh.trans ht).trans_eq (mul_comm _ _))
    have ha := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) hs.le
    change |Q.coord z i| < Q.s
    linarith [abs_sub_abs_le_abs_sub (Q.coord z i) (Q.U.symm y i), hy i]
  refine ⟨hz, ?_⟩
  intro e h
  cases e with
  | full => simp [Window.target]
  | empty => simp [Window.target]
  | half =>
    have hfar : δ^2 * Q.s < |Q.coord z (firstAxis d)| := by
      by_contra! hn
      apply h
      rw [ite_eq_left rfl]
      intro i
      by_cases hi : i = firstAxis d
      · subst i
        rw [ite_eq_left rfl]
        exact hn
      simpa only [ite_eq_right hi] using (hz i).le
    have hm (a : ℝ) : stretch d j * a < 0 ↔ a < 0 := by
      simpa using (show stretch d j * a < stretch d j * 0 ↔ a < 0 from mul_lt_mul_iff_right₀ hL)
    simp only [Window.target, Set.mem_ofPred_eq, Window.height, moved_coord hj, hm]
    have hp := abs_le.mp (hy (firstAxis d))
    change Q.coord z (firstAxis d) - Q.U.symm y (firstAxis d) < 0 ↔ Q.coord z (firstAxis d) < 0
    rcases lt_abs.mp hfar with h' | h' <;> constructor <;> intro h'' <;> linarith

end RoundDrop.Blowup
