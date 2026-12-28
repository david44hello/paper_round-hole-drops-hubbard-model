-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsDecode
public import RoundDrop.PositionsInterpolate

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.Expanding

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Discrete HubbardRegion.Large HubbardRegion.Orbital
open HubbardSurface.Sec1 HubbardSurface.Sec5
variable {W R M E ε C ζ η : ℝ} {t : Sample}

variable {Q : Box d.toNat} {σ : State Q}

open Classical in
def boxLoss (d : Dim) (j : ℕ) (ζ : ℝ) (Q : Box d.toNat) (R W : ℝ) (σ : State Q) :=
  ∑ S, basisProb σ S * if BoxOK d j ζ W R Q (emptySites S) then (0:ℝ) else 1

open Classical in
def verdict (d : Dim) (j : ℕ) (ζ W R : ℝ) (ξ : PointConfig d.toNat W) :=
  if approved d j ζ W R ξ then (1:ℝ) else 0

def ReadsOriginal (d : Dim) (j : ℕ) (ζ W : ℝ) (s : Sample) (Φ : PointConfig d.toNat W → ℝ) :=
  ∀ (S : Occupation d s) (x : Sites d s),
    let ξ := otherWindowHoleConfig d s.L (s.R d) W (s.R_pos d) x S
    Φ ξ = verdict d j ζ W (s.R d) ξ

def ReadsBox (d : Dim) (j : ℕ) (ζ W R : ℝ) (hR : 0 < R) (Q : Box d.toNat)
    (Φ : PointConfig d.toNat W → ℝ) :=
  ∀ (S : Finset (↥Q.sites × Fin 2)) (x : ↥Q.sites),
    let ξ := boxOtherWindowHoleConfig Q R W hR x S
    Φ ξ = verdict d j ζ W R ξ

theorem sensor (d : Dim) (j : ℕ) (ζ W : ℝ) (s : Sample)
    (Q : Fin k → Box d.toNat) :
    ∃ Φ : PointConfig d.toNat W → ℝ, Continuous Φ ∧ (∀ ξ, 0 ≤ Φ ξ) ∧
      (∀ ξ, |Φ ξ| ≤ 1) ∧ ReadsOriginal d j ζ W s Φ ∧
      ∀ b, ReadsBox d j ζ W (s.R d) (s.R_pos d) (Q b) Φ := by
  classical
  let A := fun u : Occupation d s × Sites d s =>
    otherWindowHoleConfig d s.L (s.R d) W (s.R_pos d) u.2 u.1
  let B := fun (b : Fin k) (u : Finset (↥(Q b).sites × Fin 2) × ↥(Q b).sites) =>
    boxOtherWindowHoleConfig (Q b) (s.R d) W (s.R_pos d) u.2 u.1
  have hfin := (Set.finite_range A).union (Set.finite_iUnion (fun b => Set.finite_range (B b)))
  obtain ⟨Φ,hc,hb,he⟩ := Interpolate.continuous_event hfin (approved d j ζ W (s.R d))
  exact ⟨Φ,hc,fun ξ => (hb ξ).1,fun ξ => by rw [abs_of_nonneg (hb ξ).1]; exact (hb ξ).2,
    fun S x => he _ (Or.inl ⟨(S,x),rfl⟩),
    fun b S x => he _ (Or.inr (Set.mem_iUnion.mpr ⟨b,(S,x),rfl⟩))⟩

theorem observed_le (hj : 1 ≤ j) (hρ : Projected d j s ρ) (hL : 4*W*s.R d ≤ s.L)
    (Φ : PointConfig d.toNat W → ℝ) (hΦ : Continuous Φ) (hb : ∀ ξ, |Φ ξ| ≤ 1)
    (ho : ReadsOriginal d j ζ W s Φ) :
    (∫ ξ, Φ ξ ∂(typicalHoleProcessLaw d s.L (s.R d) W (s.R_pos d) j hj
      hρ.1 ρ hρ.2.1 hρ.2.2.1 hρ.2.2.2 : Measure (PointConfig d.toNat W))) ≤
      ballProbability d s j ζ ρ := by
  classical
  rw [integral_typicalHoleProcessLaw _ _ _ _ _ _ _ _ hΦ hb]
  obtain ⟨hn,hp,htr,hsub⟩ := hρ
  have hcard : Fintype.card (Sites d s) = torusSites d s.L := by
    simp [Sites, Site, torusSites]
  have hs : LinearMap.range ρ ≤ projectedSpace (Sites d s) ⊓
      electronSector (Sites d s × Fin 2) (Fintype.card (Sites d s) - j) := by rwa [hcard]
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [inv_mul_le_iff₀ hj',ballProbability,Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hz : basisProb ρ S = 0
  · simp [hz]
  have hv : NoDouble S ∧ S.card = Fintype.card (Sites d s) - j := by
    by_contra! hbad
    exact hz (basisProb_eq_zero_of_not_mem_range hs
      (by by_cases hnd : NoDouble S
          · exact Or.inr (hbad hnd)
          · exact Or.inl hnd))
  have he : (emptySites S).card = j := by
    have hc := card_emptySites_of_noDouble hv.1
    have hcast : Fintype.card (Sites d s) = Fintype.card (Site d.toNat s.L) := rfl
    have := hv.2
    omega
  split
  · rw [mul_comm (j:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (basisProb_nonneg hp _)
    refine le_trans (Finset.sum_le_sum (fun x _ => (le_abs_self _).trans
      (hb (otherWindowHoleConfig d s.L (s.R d) W (s.R_pos d) x S)))) ?_
    simp [he]
  rename_i hh
  rw [Finset.sum_eq_zero, mul_zero, mul_zero]
  intro x hx
  rw [ho S x,verdict]
  exact ite_eq_right fun ha => hh ⟨hv.1,torus_read hL S he x hx ha⟩

lemma box_test (h : ValidState Q j σ) (hj : 1 ≤ j) (hR : 0 < R)
    (Φ : PointConfig d.toNat W → ℝ) (hΦ : ∀ ξ, 0 ≤ Φ ξ)
    (ho : ReadsBox d j ζ W R hR Q Φ) :
    1 - boxLoss d j ζ Q R W σ ≤ boxBoundaryHoleFrac Q R W j σ +
      boxTypicalHoleAvg Q R W hR j Φ σ := by
  classical
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [boxBoundaryHoleFrac,boxTypicalHoleAvg,← mul_add,le_inv_mul_iff₀ hj',
    sub_eq_add_neg,boxLoss]
  conv_lhs => arg 2; arg 1; rw [← sum_basisProb_eq_one h.2.2.1]
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases hz : basisProb σ S = 0
  · simp [hz]
  have hS := result_count h hz
  rw [← mul_add (basisProb σ S) _ _]
  split
  · rename_i hn
    let P := boxIsInteriorSite Q ⌈W*R⌉₊
    have he : (∑ x ∈ (emptySites S).filter P, Φ (boxOtherWindowHoleConfig Q R W hR x S)) =
        (((emptySites S).filter P).card:ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))
        (fun x hx => by
          rw [ho S x,verdict,ite_eq_left (box_read hS hn hR (Finset.mem_filter.mp hx).1)])]
      simp
    rw [he,mul_zero,neg_zero,add_zero,mul_comm]
    have hcard := Finset.card_filter_add_card_filter_not (s := emptySites S) P
    rw [hS] at hcard
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_eq
      (hcard.symm.trans (Nat.add_comm _ _)))) (basisProb_nonneg h.2.1 _)
  rw [mul_one,add_neg_cancel,mul_zero]
  refine mul_nonneg (basisProb_nonneg h.2.1 _) (add_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun x _ => ?_))
  exact hΦ _

end RoundDrop.Positions.Expanding
