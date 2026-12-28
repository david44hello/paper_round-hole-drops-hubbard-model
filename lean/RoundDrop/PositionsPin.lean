-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsCore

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

open Relocate
variable {τ : ℝ} {N : ℕ}

/-- A box label with small enough energy excess and all but τ of its
charge captured in a fixed cube has small failure probability. The box
size has no upper bound in this statement. -/
def Pin (d : Dim) (j : ℕ) (ζ W ε τ : ℝ) (N : ℕ) : Prop :=
  ∀ M, 16*W ≤ M → ∀ t : Sample, Boxes.TorusAt d M t → 2 ≤ t.R d → (N:ℝ) ≤ t.R d →
    ∀ Q, boxSides d Q M (t.R d) → ∀ (u : Label d j t) (Ω : Finset (Sites d t)),
    Ω ⊆ boxImage d t Q → ∀ k, N ≤ k → ∀ c : Cut d (t.R d) k,
    value u Ω c ≤ energyAt d j + τ →
    ∀ B p, (j:ℝ) - captured p W (t.R d) (move (chart d t Q B) (u.kernel Ω)) ≤ τ →
      1-ε ≤ chance u (ok d j ζ W t Q)

theorem pin (hs : ContinuumSize d C) (hj : 1 ≤ j) (hw : 1 ≤ W)
    (hl : spanScale d C j ≤ 16*W) (he : 0 < ε) (h : Ready d j ζ W (ε/2)) :
    ∃ τ, 0 < τ ∧ ∃ N, Pin d j ζ W ε τ N := by
  by_contra! hf
  have hex (n : ℕ) :
      ∃ (s : Sample) (v : Label d j s) (A : Finset (Sites d s)) (c : Cut d (s.R d) n),
        (n:ℝ) ≤ s.R d ∧ Boxes.TorusAt d (4*W) s ∧ particleCount (v.kernel A) = j ∧
        value v A c ≤ limitBill d j (tol (n+1)) ∧
        chance v (Portable d j ζ W s) < 1-ε + (tol (n+1))^2 := by
    have ht := tol_pos (n+1)
    have ht' : tol (n+1) < 1 := by
      rw [tol,div_lt_iff₀ (by positivity)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hb := hf _ (pow_pos ht 2) n
    unfold Pin at hb
    push Not at hb
    obtain ⟨M,hm,t,ht₁,hr,hR,Q,hQ,u,Ω,hΩ,k,hk,c,hval,B,p,hc,hbad⟩ := hb
    obtain ⟨s,v,A,c',hs',hs₁,hv,hv',hp⟩ :=
      one_box hw hm ht₁ hr hQ u Ω hΩ c hk ht ht' hj hval hc ζ
    exact ⟨s,v,A,c',hR.trans_eq hs'.symm,hs₁,hv,hv',hp.trans_lt (by linarith only [hbad])⟩
  choose t u Ω c hr ht htrace hcost hbad using hex
  have hgood := h.apply hs hj hl (by linarith) t u Ω c
    (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop) ht (by
      simp only [htrace]; exact tendsto_const_nhds) (limit_bill d j) hcost
  have hlim := (tol_zero.comp (tendsto_add_atTop_nat 1)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hlim
  obtain ⟨n,hn,hn'⟩ := (hgood.and_eventually (hlim.eventually_lt_const (half_pos he))).exists
  have hv : tol (n+1)^2 < ε/2 := hn'
  linarith only [hbad n,hn,hv]

end RoundDrop.Positions.Expanding
