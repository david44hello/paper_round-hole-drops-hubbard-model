-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsPin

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

open Relocate HubbardSurface.CellMeas
variable {Q : Box d.toNat} {δ τ : ℝ} {N : ℕ}

open Classical in
def failure (d : Dim) (j : ℕ) (ζ W : ℝ) (s : Sample) (Q : Box d.toNat) (ρ : Operators d s) :=
  ∑ X, (if ok d j ζ W s Q X then (0:ℝ) else 1) * holeSetProb ρ X

def loss (d : Dim) (j : ℕ) (ζ W : ℝ) (s : Sample) (Q : Box d.toNat) (u : Label d j s) :=
  1 - chance u (ok d j ζ W s Q)

lemma loss_range (ζ W : ℝ) (Q : Box d.toNat) (u : Label d j s) :
    loss d j ζ W s Q u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (chance_range _ _).2,sub_le_self _ (chance_range _ _).1⟩

lemma loss_average {c : Cut d (s.R d) k} {r : ℝ} (p : Result d j s ρ r)
    (q : ∀ i, Refine d j s (p.state i) c ε) :
    mean (prob p q) (fun i => loss d j ζ W s Q (selected p q i)) = failure d j ζ W s Q ρ := by
  classical
  have he (X) : mean (prob p q) (fun i => ‖(selected p q i).f X‖^2) = holeSetProb ρ X := by
    rw [p.law]
    simp_rw [fun i => (q i).law X]
    exact total p q (fun i k => ‖((q i).data k).f X‖^2)
  have hl (u : Label d j s) : loss d j ζ W s Q u =
      ∑ X, (if ok d j ζ W s Q X then (0:ℝ) else 1) * ‖u.f X‖^2 := by
    rw [loss,chance,mean]
    conv_lhs => lhs; rw [← u.norm.unit]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun X _ => by by_cases hx : ok d j ζ W s Q X <;> simp [hx,weightsOf]
  simp only [hl,failure,← he,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Keep the failure of the portable event as an extra observable of
F's box readout. At sufficiently low energy, failure forces missing charge
in every possible small cube. -/
structure Packet (d : Dim) (j : ℕ) (M ζ W ε δ : ℝ) (s : Sample) (σ : Operators d s)
    (k : ℕ) (Q : Box d.toNat) where
  box : BoxSlice d j M s σ k
  bad : Fin box.data.count → ℝ
  range : ∀ i, bad i ∈ Set.Icc (0:ℝ) 1
  avg : mean box.data.mass bad = failure d j ζ W s Q σ
  bound : ∀ i z, scaledFunctional d (box.data.kernel i) box.data.cut.coeff (s.R d)
      box.data.cut.blocks box.data.cut.step (fun a => Pi.single a 1) ≤ energyAt d j + δ →
    ε < bad i → δ + captured z W (s.R d) (box.data.kernel i) ≤ j

lemma make_packet {k j : ℕ} {σ : Operators d s}
    (p : Slice d j (Sites d s) (fun i => Pi.single i 1) (s.R d) (scaledState d j s σ) k)
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hr : 2 ≤ s.R d)
    (hQ : boxSides d Q M (s.R d)) (hl : 4*M*s.R d ≤ s.L)
    (hp : ∀ i, (p.kernel i).sites ⊆ boxImage d s Q)
    (b : Fin p.count → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (he : mean p.mass b = failure d j ζ W s Q σ)
    (hu : ∀ B : ℕ, (∀ i, Q.side i + 2 * B ≤ s.L) → ∀ i z,
      scaledFunctional d (p.kernel i) p.cut.coeff (s.R d) p.cut.blocks p.cut.step
        (fun a => Pi.single a 1) ≤ energyAt d j + δ → ε < b i →
      δ + captured z W (s.R d) (move (chart d s Q B) (p.kernel i)) ≤ j) :
    Nonempty (Packet d j M ζ W ε δ s σ k Q) := by
  let B := 2 ^ p.cut.blocks * p.cut.step
  let c := chart d s Q B
  have hg := Relocate.gap p.cut hk hM hr hQ hl
  have hL : ∀ i, Q.side i + 2 * B ≤ s.L := fun i => (hg i).2
  have hm (r) (i : Fin d.toNat) (t) (ht : Valid p.cut.blocks p.cut.step t) :
      Matches c (p.kernel r) (t • Pi.single i 1) (t • Pi.single i 1) :=
    matches_box hL (hp r) i t ht.2.le
  refine ⟨⟨⟨⟨p.cut,p.count,p.mass,p.weights,fun r => move c (p.kernel r),
    fun r => admissible_move c (p.admissible r),p.loss,p.nonneg,?_,?_,?_⟩,?_⟩,b,hb,he,?_⟩⟩
  · intro r
    rw [move_count]
    exact p.trace r
  · simp only [move_count]
    exact p.short
  · have he (r) := functional (d := d) (e := fun i => Pi.single i 1)
      (e' := fun i => Pi.single i 1) (p.admissible r) (hm r) p.cut.coeff (s.R d)
    simp only [he]
    exact p.expense
  swap
  · intro i z he' hbad
    refine hu B hL i z ?_ hbad
    exact ((functional (d := d) (e := fun i => Pi.single i 1)
      (e' := fun i => Pi.single i 1) (p.admissible i) (hm i) p.cut.coeff (s.R d)).symm.le.trans he')
  intro r y hy i
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have hh := place_box hL (hp r hx) i
  have h0 : (0:ℤ) ≤ c.place x i := (Int.natCast_nonneg _).trans hh.1
  have h1 : (c.place x i:ℝ) < (Q.side i:ℝ) + B := by exact_mod_cast hh.2
  have h2 : (Q.side i:ℝ) + 2*(B:ℝ) ≤ 4*M*s.R d := (hg i).1
  exact ⟨by exact_mod_cast h0,by linarith [Nat.cast_nonneg (α := ℝ) B]⟩

lemma thin_packet {q : ℕ} (h : k ≤ q) (b : Packet d j M ζ W ε δ s ρ q Q) :
    Nonempty (Packet d j M ζ W ε δ s ρ k Q) := by
  let A := b.box.data
  have ht : tol q ≤ tol k :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  let c : Cut d (s.R d) k :=
    ⟨A.cut.coeff,A.cut.blocks,A.cut.step,A.cut.valid,A.cut.close.trans ht,
      h.trans A.cut.least,A.cut.diameter.trans ht⟩
  exact ⟨⟨⟨⟨c,A.count,A.mass,A.weights,A.kernel,A.admissible,A.loss,A.nonneg,A.trace,
    A.short.trans ht,A.expense.trans (add_le_add le_rfl ht)⟩,b.box.confine⟩,b.bad,b.range,b.avg,b.bound⟩⟩

theorem packet_exists (hj : 1 ≤ j) (hM : 1 ≤ M) (hE : 0 < E)
    (hbig : 16*W ≤ M) (hpin : Pin d j ζ W ε δ N) (k : ℕ) :
    ∃ A : ℝ, ∀ (s : Sample) (ρ : Operators d s) (Q : Box d.toNat),
      A ≤ s.R d → Boxes.TorusAt d M s → boxSides d Q M (s.R d) → InBox d s ρ Q →
      Projected d j s ρ → scaledState d j s ρ ≤ E → Nonempty (Packet d j M ζ W ε δ s ρ k Q) := by
  have h := one_body_estimate d j
  have ha : 0 < 4*M := by linarith
  have hA : 0 < 4*M+1 := by linarith
  obtain ⟨α,he,hb⟩ := choose_budget d (k+N+1) E
  obtain ⟨C,R₁,hc,ho⟩ := h (k+N+1) _ α ha he
  obtain ⟨r,hr,hr',hcst⟩ := hb C
  obtain ⟨R₂,hm⟩ := measurement d j hj ha hA (by linarith : 0 ≤ E) hr
  refine ⟨max (N:ℝ) (max 2 (max R₁ R₂)),fun s ρ Q hs hL hq hbox hρ he' => ?_⟩
  obtain ⟨hNR,hs⟩ := max_le_iff.mp hs
  obtain ⟨h2,h1,h0⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp hs
  obtain ⟨p⟩ := hm s ρ h0 hL.1 (by linarith [hL.2]) hρ he'
  obtain ⟨p',hp'⟩ := p.confined hρ hbox
  obtain ⟨c,hs',href⟩ := ho s h1 hL.1
  let q := fun i => Classical.choice (href _ (p'.proj i))
  let u := samples p' q he hc hs' he' hr' hcst
  have hu (i) : (u.kernel i).sites ⊆ Relocate.boxImage d s Q :=
    hp' ((Fintype.equivFin (Index p' q)).symm i).1

  obtain ⟨b⟩ := make_packet (σ := ρ) (ζ := ζ) (W := W) (Q := Q) (ε := ε) (δ := δ) u (Nat.succ_pos _) hM h2 hq hL.1 hu
    (fun i => loss d j ζ W s Q (selected p' q i)) (fun i => loss_range _ _ _ _)
    (loss_average p' q) (by
      intro B _ i z hev hbad
      by_contra! hlt
      have hsub : domain p' q i ⊆ Relocate.boxImage d s Q := hu i
      have hh := hpin M hbig s hL h2 hNR Q hq (selected p' q i) _ hsub (k+N+1) (by omega) c hev B z
        (le_of_lt (sub_lt_iff_lt_add.mpr hlt))
      unfold loss at hbad
      linarith only [hh,hbad])
  exact thin_packet (by omega) b

end RoundDrop.Positions.Expanding
