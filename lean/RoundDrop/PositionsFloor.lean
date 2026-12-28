-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsMarked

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

variable {δ τ : ℝ} {N : ℕ} {Q : Box d.toNat}

lemma failure_le_one (h : Projected d j s ρ) : failure d j ζ W s Q ρ ≤ 1 := by
  classical
  rw [failure,hole_sum (d := d) (s := s)]
  conv_rhs => rw [← sum_basisProb_eq_one h.2.2.1]
  exact Finset.sum_le_sum fun S _ =>
    mul_le_of_le_one_left (basisProb_nonneg h.2.1 S) (by split <;> norm_num)

/-- F's modified functional, now charging failure of the entire portable
configuration. Concentration of the limiting cloud rules out a persistent
deficit for a low-cost component. -/
theorem packet_floor {ι : ℕ → Type} {R a : ℕ → ℝ} {N u : ℕ → ℕ}
    {K : ∀ n, ι n → Kernel (Lattice d)} {bad : ∀ n, ι n → ℝ}
    (hs : Scales d R a N u) (hp : ∀ n, 0 < R n) (hr : Tendsto R atTop atTop)
    (hv : ∀ n i, AdmissibleKernel (K n i)) (hM : 1 ≤ M)
    (hz : ∀ n i, ∀ x ∈ (K n i).sites, ∀ a, (x a : ℝ) ∈ Set.Icc 0 (M * R n))
    (hb : ∀ n i, bad n i ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ n i p, latCost d R a N u K n i ≤ cost (whole d) j + δ → ε < bad n i →
      δ + captured p W (R n) (K n i) ≤ j) (hle : τ ≤ δ)
    (hW : 0 < W) (hτ : 0 < τ) (hε : 0 < ε) (hc : Controls d j W τ δ) :
    CostFloor (fun n i => latCost d R a N u K n i + τ * (1 - bad n i))
      (Mixture.missing j K) (cost (whole d) j + τ * (1 - ε)) := by
  intro k i c hk hm ht
  obtain ⟨z,hz',l,hl,ht'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => bad (k n) (i n)) (fun n => hb _ _)
  let f := k ∘ l
  let L := fun n => K (f n) (i (l n))
  let b := c - τ * (1-z)
  have hf : StrictMono f := hk.comp hl
  have he := hs.subseq hf
  have hx : Tendsto (fun n => latCost d R a N u K (f n) (i (l n))) atTop (𝓝 b) := by
    simpa only [Function.comp_def,add_sub_cancel_right,f,b] using
      ((ht.comp hl.tendsto_atTop).sub ((ht'.const_sub 1).const_mul τ))
  have hy := (lemma_5_1 d j).1 M (R ∘ f) L hM (fun n => hp _) (hr.comp hf.tendsto_atTop)
    (fun n => hz _ _) (a ∘ f) (u ∘ f) (N ∘ f) (alpha d) b (fun n => ⟨hv _ _,he.valid n⟩)
    ⟨alpha_pos d,le_rfl⟩ he.coefficient he.least he.diameter
    (missing_limit (v := fun n => particleCount (L n)) (hm.comp hl.tendsto_atTop)) hx
  have hmin := compact_lower hy
  by_cases htau : b < cost (whole d) j + τ
  · obtain ⟨m,v,F,hmono,hi,hn,hlim,hv',hg,hF,_,hfin,hE,_⟩ := hy
    rw [div_self (alpha_pos d).ne',one_mul] at hE
    obtain ⟨p,hp'⟩ := hc v b ⟨hi,hn,hv',hg,hfin,F,hF,hE⟩ htau
    have hze : z ≤ ε := by
      by_contra! hze'
      have hh := ((hx.eventually_lt_const
        (htau.trans_le (add_le_add le_rfl hle))).and (ht'.eventually_const_lt hze'))
      obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hmono.tendsto_atTop.eventually hh)
      let g := fun n => m (n+n₀)
      have hg' : Tendsto g atTop atTop := hmono.tendsto_atTop.comp (tendsto_add_atTop_nat n₀)
      have hcap := captured_limit (j := j) (R := R ∘ f ∘ g) (K := L ∘ g)
        (b := fun _ => δ) (fun _ => hp _) (hr.comp (hf.tendsto_atTop.comp hg'))
        (fun _ => hv _ _) (hlim.comp (tendsto_add_atTop_nat n₀))
        tendsto_const_nhds hW (fun n y => hd _ _ y (hn₀ _ (Nat.le_add_left n₀ n)).1.le
          (hn₀ _ (Nat.le_add_left n₀ n)).2) p
      linarith only [hp',hcap]
    unfold b at hmin
    linarith only [hmin,mul_le_mul_of_nonneg_left hze hτ.le]
  unfold b at htau
  linarith only [htau,mul_nonneg hτ.le hε.le,mul_le_mul_of_nonneg_left hz'.2 hτ.le]

lemma modified_floor {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)} {D : ℕ → Box d.toNat}
    (hM : 1 ≤ M) (hr : Tendsto (fun n => (t n).R d) atTop atTop)
    (hW : 0 < W) (hle : τ ≤ δ) (hτ : 0 < τ) (hε : 0 < ε) (hc : Controls d j W τ δ)
    (A : ∀ n, Packet d j M ζ W (ε/2) δ (t n) (σ n) n (D n))
    (hu : ∀ n, scaledState d j (t n) (σ n) ≤
      cost (whole d) j + τ * (failure d j ζ W (t n) (D n) (σ n) - ε)) : False := by
  let F := fun n => (A n).box.data
  let R := fun n => (t n).R d
  let K := fun n => (F n).kernel
  let Y := latCost d R (fun n => (F n).cut.coeff) (fun n => (F n).cut.blocks)
    (fun n => (F n).cut.step) K
  let Z := fun n i => Y n i + τ * (1 - (A n).bad i)
  have hp (n) := (t n).R_pos d
  have hf : CostFloor Z (Mixture.missing j K) (cost (whole d) j + τ * (1 - ε/2)) :=
    packet_floor (cut_scales hp (fun n => (F n).cut)) hp hr
      (fun n => (F n).admissible) (M := 4*M) (by linarith) (fun n => (A n).box.confine)
      (fun n => (A n).range) (fun n => (A n).bound) hle hW hτ (half_pos hε) hc
  have h : Brackets (fun n => (F n).mass) Z (Mixture.missing j K) (fun n => (F n).loss)
      (cost (whole d) j + τ * (1 - ε)) := by
    refine ⟨fun n => (F n).weights,?_,fun n i => sub_nonneg.mpr ((F n).trace i),
      fun n => (F n).nonneg,?_,?_⟩
    · intro n i
      refine add_nonneg ?_ (mul_nonneg hτ.le (sub_nonneg.mpr (((A n).range i).2)))
      obtain ⟨_,_,_,hh⟩ := resolve ((F n).admissible i)
      have ha := (F n).cut.valid.1
      refine add_nonneg (mul_nonneg (sq_nonneg _)
        (hh.lower ((F n).admissible i) ⟨ha.1.le,ha.2.le.trans (alpha_le_one d)⟩ _ _ _)) ?_
      have hR : 0 < R n := hp n
      have he := exchange_pos d
      positivity
    · have ht := tol_zero.const_add (cost (whole d) j + τ * (1 - ε))
      rw [add_zero] at ht
      refine ⟨_,ht,fun n => ?_⟩
      have he : mean (F n).mass (Y n) + mean (F n).mass (F n).loss ≤
          scaledState d j (t n) (σ n) + tol n := (F n).expense
      have hmean : mean (F n).mass (A n).bad = failure d j ζ W (t n) (D n) (σ n) := (A n).avg
      simp only [Z,mean_add,mean_scale,mean_sub,(F n).weights.const,hmean]
      linarith only [he,hu n]
    exact squeeze_zero (fun n => (F n).weights.le_mean fun i => sub_nonneg.mpr ((F n).trace i))
      (fun n => (F n).short) tol_zero
  linarith only [h.lower hf,mul_pos hτ hε]

theorem uniform_floor (hj : 1 ≤ j) (hM : 1 ≤ M) (hW : 0 < W) (hle : τ ≤ δ) (hτ : 0 < τ)
    (hε : 0 < ε) (hc : Controls d j W τ δ)
    (hbig : 16*W ≤ M) (hpin : Pin d j ζ W (ε/2) δ N) :
    ∃ A : ℝ, ∀ (s : Sample) (ρ : Operators d s) (Q : Box d.toNat),
      A ≤ s.R d → Boxes.TorusAt d M s → boxSides d Q M (s.R d) → InBox d s ρ Q →
      Projected d j s ρ → cost (whole d) j + τ * (failure d j ζ W s Q ρ - ε) ≤
        scaledState d j s ρ := by
  by_contra! hbad
  have hn (n : ℕ) : ∃ (s : Sample) (ρ : Operators d s) (Q : Box d.toNat),
      (n:ℝ) ≤ s.R d ∧ Nonempty (Packet d j M ζ W (ε/2) δ s ρ n Q) ∧
      scaledState d j s ρ ≤ cost (whole d) j + τ * (failure d j ζ W s Q ρ - ε) := by
    have he := cost_nonnegative (whole d) j
    obtain ⟨A,hA⟩ := packet_exists (d := d) (E := cost (whole d) j + τ + 1) hj hM
      (by positivity) hbig hpin n
    obtain ⟨s,ρ,Q,hR,hL,hQ,hb,hp,hl⟩ := hbad (max A (n:ℝ))
    obtain ⟨ha,hN⟩ := max_le_iff.mp hR
    refine ⟨s,ρ,Q,hN,hA s ρ Q ha hL hQ hb hp ?_,hl.le⟩
    have hm := failure_le_one (Q := Q) (ζ := ζ) (W := W) hp
    linarith only [hl,mul_le_mul_of_nonneg_left hm hτ.le,mul_pos hτ hε]
  choose t σ D hr hm hu using hn
  exact modified_floor hM (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop)
    hW hle hτ hε hc (fun n => Classical.choice (hm n)) hu

end RoundDrop.Positions.Expanding
