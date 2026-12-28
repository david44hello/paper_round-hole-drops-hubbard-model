-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsObserve
public import RoundDrop.PositionsFloor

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

open HubbardSurface.CellMeas
variable {Q : Box d.toNat} {σ : State Q}
  {τ γ δ : ℝ} {N : ℕ}

lemma box_insert_law (h : ∀ T, (∑ S : Occupation d s with restrictBox s Q S = T, basisProb ρ S) =
    basisProb σ T) : failure d j ζ W s Q ρ = boxLoss d j ζ Q (s.R d) W σ := by
  classical
  rw [failure,Readout.hole_sum,boxLoss]
  simp_rw [← h,Finset.sum_filter,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Finset (↥Q.sites × Fin 2)))]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [ok,restrict_empty,ite_mul,mul_comm]

theorem box_insert (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Sample) (q j : ℕ) (Q : Box d.toNat),
      1 ≤ q → (∀ a, q ≤ Q.side a ∧ Q.side a ≤ 2*q) → 2*q < s.L →
      1 ≤ j → ∀ σ : State Q, ValidState Q j σ → ∃ ρ : Operators d s,
        Projected d j s ρ ∧ InBox d s ρ Q ∧
        (∀ ζ W, failure d j ζ W s Q ρ = boxLoss d j ζ Q (s.R d) W σ) ∧
        stateDopingY d s.L s.U j ρ ≤ stateExpect (boxHamiltonian Q (exchangeJ s.U) j) σ +
          exchangeDensity d.toNat * exchangeJ s.U * Q.sites.card +
          C * exchangeJ s.U * (q : ℝ)^(d.toNat-1) := by
  obtain ⟨C,hC,hh⟩ := Sec4.lemma_4_1_state d
  refine ⟨C,hC,?_⟩
  intro s q n Q hq hQ hL hn σ hσ
  obtain ⟨ρ,hN,hp,ht,hr,he,hs,hv,_⟩ := hh q 1 n s.L s.U Q (fun _ => 0) σ hq hQ le_rfl
    hn hσ.1 s.valid hL s.positive (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
    hσ.2.1 hσ.2.2.1 hσ.2.2.2
  rw [one_mul] at hN hr
  rw [one_mul,Nat.cast_one,one_mul] at he
  refine ⟨ρ,⟨hN,hp,ht,hr⟩,?_,fun ζ W => box_insert_law ?_,he⟩
  · intro S hS
    simpa using! hs S hS.ne'
  intro T
  simpa only [zero_add,restrictBox] using! hv 0 T

theorem box_charge (hj : 1 ≤ j) (hM : 1 ≤ M) (hW : 0 < W) (hτ : 0 < τ)
    (hε : 0 < ε) (hc : Controls d j W τ δ) (hγ : 0 < γ)
    (hle : τ ≤ δ) (hbig : 16*W ≤ M) (hpin : Pin d j ζ W (ε/2) δ N) :
    ∃ A : ℝ, ∀ (s : Sample), A ≤ s.R d → ∀ Q, boxSides d Q M (s.R d) →
      ∀ σ : State Q, ValidState Q j σ →
        cost (whole d) j + τ * (boxLoss d j ζ Q (s.R d) W σ - ε) ≤
          s.R d ^ 2 * Large.energyAt (d := d) s Q j σ + γ := by
  obtain ⟨C,hC,hins⟩ := box_insert d
  obtain ⟨A,hA⟩ := uniform_floor hj hM hW hle hτ hε hc hbig hpin
  refine ⟨max 2 (max A (C * (M+1) ^ (d.toNat-1) / γ)),fun s hr Q hQ σ hσ => ?_⟩
  obtain ⟨hr₂,hh⟩ := max_le_iff.mp hr
  obtain ⟨ha,hb⟩ := max_le_iff.mp hh
  obtain ⟨t,ht,hL,hqL⟩ := Boxes.torus_choice d s.positive hM hr₂
  have he : t.R d = s.R d := by rw [Sample.R,ht,Sample.R]
  rw [he] at hqL
  let q := ⌈M*s.R d⌉₊
  have hmr : 1 ≤ M*s.R d := one_le_mul_of_one_le_of_one_le hM (by linarith)
  have hq : 1 ≤ q := by exact_mod_cast (hmr.trans (Nat.le_ceil _) : (1:ℝ) ≤ q)
  have hqu : (q:ℝ) ≤ (M+1)*s.R d := by
    have hh : (q:ℝ) < M*s.R d+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  obtain ⟨ρ,hρ,hin,hlaw,hcost⟩ := hins t q j Q hq hQ hqL hj σ hσ
  have hh := hA t ρ Q (he.symm ▸ ha) hL (by rwa [he]) hin hρ
  rw [hlaw ζ W,scaledState,he,ht] at hh
  have hm := mul_le_mul_of_nonneg_left hcost (sq_nonneg (s.R d))
  rw [mul_add,ht] at hm
  exact hh.trans (hm.trans (add_le_add le_rfl (Boxes.boundary (s := s) (d := d) hC hγ hqu hb)))

theorem local_window (hj : 1 ≤ j) (hM : 1 ≤ M) (hW : 0 < W) (hτ : 0 < τ)
    (hε : 0 < ε) (hc : Controls d j W τ δ) (hγ : 0 < γ) (hC : 0 < C)
    (hle : τ ≤ δ) (hbig : 16*W ≤ M) (hpin : Pin d j ζ W (ε/2) δ N) :
    ∃ A : ℝ, ∀ s : Sample, A ≤ s.R d →
      ∀ Q, boxSides d Q M (s.R d) → ∀ n : ℕ, 1 ≤ n → n ≤ j →
      ∀ σ : State Q, ValidState Q n σ →
      ∀ (Φ : PointConfig d.toNat W → ℝ), (∀ ξ, 0 ≤ Φ ξ) →
      ReadsBox d j ζ W (s.R d) (s.R_pos d) Q Φ →
        cost (whole d) n + τ / j * n *
          (1 - boxTypicalHoleAvg Q (s.R d) W (s.R_pos d) n Φ σ -
            boxBoundaryHoleFrac Q (s.R d) W n σ - ε - (if (n:ℝ) < j then 1 else 0)) ≤
          s.R d ^ 2 * localCost (d := d) s C ⌈M*s.R d⌉₊ Q n σ + 2*γ := by
  obtain ⟨A,hA⟩ := box_charge hj hM hW hτ hε hc hγ hle hbig hpin
  obtain ⟨B,_,hB⟩ := Boxes.uniform hM hγ (corollary_5_3 d) j
  let D := C * (M+1) ^ (d.toNat-1) / γ
  refine ⟨max (max A B) (max 1 D),fun s hr Q hQ n hn hnj σ hσ Φ hΦ ho => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr
  obtain ⟨ha,hb⟩ := max_le_iff.mp h₁
  obtain ⟨hr₁,hd⟩ := max_le_iff.mp h₂
  have hqu : (⌈M*s.R d⌉₊:ℝ) ≤ (M+1)*s.R d := by
    have hmr := one_le_mul_of_one_le_of_one_le hM hr₁
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ M*s.R d)]
  have hbd := Boxes.boundary (s := s) (d := d) hC hγ hqu hd
  unfold localCost
  rw [mul_sub (s.R d ^ 2)]
  rcases hnj.eq_or_lt with rfl|hlt
  · have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [ite_eq_right (lt_irrefl _),sub_zero,div_mul_cancel₀ _ hnp.ne']
    have h := hA s ha Q hQ σ hσ
    have hw := mul_le_mul_of_nonneg_left (box_test hσ hn (s.R_pos d) Φ hΦ ho) hτ.le
    linarith only [h,hbd,hw]
  rw [ite_eq_left (by exact_mod_cast hlt : (n:ℝ) < j)]
  have hnon : 0 ≤ boxTypicalHoleAvg Q (s.R d) W (s.R_pos d) n Φ σ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (basisProb_nonneg hσ.2.1 _) (Finset.sum_nonneg fun _ _ => hΦ _))
  have hbo := boundary_lo (W := W) (R := s.R d) hσ
  have hl := hB s hb Q hQ n hn hnj hσ.1
  have hle : boxEnergy Q (exchangeJ s.U) n ≤ stateExpect
      (boxHamiltonian Q (exchangeJ s.U) n) σ :=
    ground_le_expect _ _ _ hσ.2.1 hσ.2.2.1 hσ.2.2.2
  have hneg : τ / j * n * (1 - boxTypicalHoleAvg Q (s.R d) W (s.R_pos d) n
      Φ σ - boxBoundaryHoleFrac Q (s.R d) W n σ - ε - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hnon,hbo,hε])
  unfold Large.energyAt
  linarith only [hneg,hbd,hl,mul_le_mul_of_nonneg_left hle (sq_nonneg (s.R d))]

end RoundDrop.Positions.Expanding
