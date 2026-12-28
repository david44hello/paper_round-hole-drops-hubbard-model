-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsOpen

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

variable {g τ γ δ r₀ : ℝ} {N : ℕ}

set_option maxHeartbeats 800000 in
/-- Localize with F's signed mixed-state estimate. A single continuous
test, chosen after the list of boxes, represents every relevant lattice
event exactly. Binding pays for terms split among smaller boxes. -/
theorem estimate_positions (hj : 1 ≤ j) (hW : 0 < W) (hτ : 0 < τ) (hg : τ ≤ g)
    (hgap : Gap d j g) (hε : 0 < ε) (hc : Controls d j W τ r₀)
    (hle : τ ≤ r₀) (hpin : Pin d j ζ W (ε/2) r₀ N)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ A B : ℝ, ∀ (s : Sample), A ≤ s.R d → B ≤ s.ratio d →
      ∀ ρ : Operators d s, Projected d j s ρ →
      cost (whole d) j + τ * (1 - ballProbability d s j ζ ρ) ≤
        scaledState d j s ρ + 2*γ*j + τ*ε + (1 + cost (whole d) 1 + g + 2*τ)*δ := by
  obtain ⟨C,hC,hloc⟩ := Sec5Main.proposition_5_1_core d
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  let δ' := min δ (2*C*j/(16*W))
  have hd : 0 < δ' := by unfold δ'; positivity
  have hsmall : δ' ≤ δ := min_le_left _ _
  obtain ⟨M,hM,hm,hw⟩ := long_cut hj hW hC hd
  have hbig : 16*W ≤ M := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 16*W)).mp
      (show δ' ≤ 2*C*j/(16*W) from min_le_right _ _)
    exact le_of_mul_le_mul_left (hh.trans hm) hd
  have hm' := hm.trans (mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hM))
  obtain ⟨A,hA⟩ := local_window hj hM hW hτ hε hc hγ hC hle hbig hpin
  refine ⟨max 1 A,4*(M+1),fun s hr hl ρ hρ => ?_⟩
  obtain ⟨hR,ha⟩ := max_le_iff.mp hr
  let R := s.R d
  let q := ⌈M*R⌉₊
  let w := ⌈R⌉₊
  let t := w + ⌈W*R⌉₊
  have hL := (le_div_iff₀ (s.R_pos d)).mp hl
  obtain ⟨hw₁,_,hqL,_,hlost,hgrad⟩ := Boxes.choose_cut hR hM hC hδ hm' hL
  obtain ⟨htq,herr'⟩ := hw R hR
  have herr := herr'.trans hsmall
  obtain ⟨r,m,Q,p,n,σ,hside,hp,hs,hcnt,hfit,hσ,hloss,_,henergy,hobs⟩ :=
    hloc s.L q w t j s.U s.valid s.positive hw₁ (Nat.le_add_right _ _) htq hqL hj hρ.1 ρ
      hρ.2.1 hρ.2.2.1 hρ.2.2.2
  obtain ⟨hB,hT,_⟩ := hobs W hW le_rfl
  obtain ⟨Φ,hΦ,h0,hbound,hread,hbox⟩ := sensor d j ζ W s Q
  have ho := hT Φ hΦ hbound
  have hlength : 4*W*s.R d ≤ s.L := by
    exact (mul_le_mul_of_nonneg_right (by linarith : 4*W ≤ 4*(M+1)) (s.R_pos d).le).trans hL
  let T := fun a b => boxTypicalHoleAvg (Q b) R W (s.R_pos d) (n a b) Φ (σ a b)
  let B := fun a b => boxBoundaryHoleFrac (Q b) R W (n a b) (σ a b)
  let E := fun a b => localCost (d := d) s C q (Q b) (n a b) (σ a b)
  refine expected (ε := ε) (γ := γ) hj hτ (hτ.trans_le hg) hδ p
    (fun a => ∑ b with 1 ≤ n a b, (n a b:ℝ) * T a b)
    (fun a => ∑ b with 1 ≤ n a b, (n a b:ℝ) * B a b)
    (fun a => ∑ b with 1 ≤ n a b, E a b) (fun a => shortfall j (n a))
    ⟨hp,hs⟩ ?_ henergy hgrad (hloss.trans hlost)
    (hB.trans (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg _))) (ho.trans herr)
    (observed_le hj hρ hlength Φ hΦ hbound hread)
  intro a
  refine Pieces.total_observation hj hτ hg hε hγ (n a) (hcnt a) (T a) (B a) (E a)
    (hgap r (n a) (hcnt a)) ?_
  intro b hb
  have hnj := (Finset.single_le_sum (f := n a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)).trans (hcnt a)
  exact hA s ha (Q b) (hside b) _ hb hnj (σ a b) ⟨hfit a b,hσ a b hb⟩ Φ h0 (hbox b)

end RoundDrop.Positions.Expanding
