-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsPortable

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

open Window Trial

def Ready (d : Dim) (j : ℕ) (ζ W ε : ℝ) : Prop :=
  ∀ (l : Period), 16*W = l.val → ∀ (p : Path d j l),
    (∀ n, 4*W*(p.t n).R d ≤ (p.t n).L) →
    ∃ᶠ n in atTop, 1-ε ≤ chance (p.u n) (Portable d j ζ W (p.t n))

theorem ready (hs : ContinuumSize d C) (hb : SurfaceOrder d) (hr : RoundTheorem d)
    (hfl : FrameDeviation d) (ζ : ℝ) (hz : 0 < ζ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ W, spanScale d C j ≤ 16*W →
      8*(stretch d j * radius d) ≤ W → Ready d j ζ W ε := by
  let η := min (ζ/5) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have hηζ : 5*η ≤ ζ := by linarith [show η ≤ ζ/5 from min_le_left _ _]
  obtain ⟨N,D,hD⟩ := test_exists d hη
  let τ := ε / 2 / ((N:ℝ)+1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hNτ : N*τ ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hτ.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨δ,hδ,hloss⟩ := small_loss hfl hη hτ
  filter_upwards [eventually_ge_atTop 1,hr.2.2 _ (half_pos hη),Path.purity hs hb δ hδ,
    hloss] with j hj hshape hpure hsmall
  intro W hW hw l hL p hside
  have hl := hW.trans_eq hL
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  obtain ⟨f,P,T,r,h⟩ := p.compact hj
  obtain ⟨k,B,G,hk,hB,hG,hphase,hstrong⟩ := h.select_basis hs hj hl
    (mul_pos hδ hj') (hpure l hl p f P T r h)
  obtain ⟨F,U,hF⟩ := lift_minimum hs hj hl hG
  obtain ⟨y,hin,hdisc,_⟩ := hshape F hF.minimum
  have hsup : region P = HubbardRegion.support (periodic d l) G := by
    rw [h.support,HubbardRegion.support,HubbardRegion.support,Measure.restrict_congr_set hphase]
  have hball := hsup.symm ▸ hF.ball hj hin
  have hinside := p.containment h hj (rhoStarConst_pos d) (half_lt_self hη) hball
  have ht := trace_uniform p (k := f ∘ k) B hG hstrong (mul_pos hη hj')
  let A := fun n i => sampleSet l (p.t n) j y (D i)
  have hu : ∀ᶠ n in atTop, ∀ i, |reference d l j (p.t n) y (A n i) -
      totalMass d j (D i)| < η/2*j := by
    refine eventually_all.mpr fun i => ?_
    have hh := reference_limit hj p.scale (fun n => room_of_width hw (hside n)) y
      (hD.bounds i).1 (hD.bounds i).2.1 (hD.bounds i).2.2
    simpa only [A,totalMass,Real.dist_eq] using Metric.tendsto_nhds.mp hh _
      (mul_pos (half_pos hη) hj')
  have hconv := (h.mono.comp hk).tendsto_atTop
  intro hbad
  obtain ⟨n,⟨⟨hno,hA⟩,htrace⟩,hi⟩ :=
    ((((hconv.eventually hbad).and (hconv.eventually hu)).and ht).and
      (hk.tendsto_atTop.eventually (hinside.eventually_const_lt
        (show 1-ε/2 < 1 by linarith)))).exists
  let m := f (k n)
  let fail := fun i X => η*j ≤ |count (A m i) X - traceOn (B n) (A m i)|
  have hsuc := chance_bound (p.u m) (p.inside η y m) (Portable d j ζ W (p.t m)) fail (by
    intro X hx hX
    refine transport_counts hD hj (min_le_right _ _) hηζ hη hw (hside m) X hx.1 hx.2 (fun i => ?_)
    have hd := (abs_sub_le (count (A m i) X) (traceOn (B n) (A m i))
      (reference d l j (p.t m) y (A m i))).trans
        (add_le_add (lt_of_not_ge (hX i)).le ((abs_sub_le _ _ _).trans
          (add_le_add (htrace (A m i)).le ((hF.reference_bound y _ _).trans hdisc))))
    exact ((abs_sub_le _ _ _).trans (add_le_add hd (hA i).le)).trans (by
      linarith only [mul_pos hη hj']))
  have hh : (∑ i, chance (p.u m) (fail i)) ≤ N * τ := by
    have hb' := hsmall _ _ _ (B n) (hB n)
    refine (Finset.sum_le_sum (s := Finset.univ)
      (g := fun _ => τ) (fun i _ => hb' (A m i))).trans_eq ?_
    simp
  apply hno
  change 1-ε/2 < chance (p.u m) (p.inside η y m) at hi
  change 1-ε ≤ chance (p.u m) (Portable d j ζ W (p.t m))
  linarith only [hi,hsuc,hh,hNτ]

def value (u : Label d j s) (Ω : Finset (Sites d s)) (c : Cut d (s.R d) k) :=
  scaledFunctional d (u.kernel Ω) c.coeff (s.R d) c.blocks c.step (fun i => Pi.single i 1)

lemma value_nonneg (u : Label d j s) (Ω : Finset (Sites d s)) (c : Cut d (s.R d) k) :
    0 ≤ value u Ω c := by
  have h := u.norm.kernel u.unit Ω
  obtain ⟨_,_,_,hh⟩ := resolve h
  have ha := c.valid.1
  exact add_nonneg (mul_nonneg (sq_nonneg _)
    (hh.lower h ⟨ha.1.le,ha.2.le.trans (alpha_le_one d)⟩ _ _ _)) (volume_nonneg _ _ _)

lemma Ready.apply (h : Ready d j ζ W ε) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hL : spanScale d C j ≤ 16*W) (hw : 0 < W)
    (t : ℕ → Sample) (u : ∀ n, Label d j (t n)) (Ω : ∀ n, Finset (Sites d (t n)))
    (c : ∀ n, Cut d ((t n).R d) n)
    (hr : Tendsto (fun n => (t n).R d) atTop atTop)
    (ht : ∀ n, Boxes.TorusAt d (4*W) (t n))
    (htm : Tendsto (fun n => particleCount ((u n).kernel (Ω n))) atTop (𝓝 (j:ℝ)))
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 (energyAt d j)))
    (hcost : ∀ n, value (u n) (Ω n) (c n) ≤ z n) :
    ∃ᶠ n in atTop, 1-ε ≤ chance (u n) (Portable d j ζ W (t n)) := by
  let l : Period := ⟨16*W,by positivity⟩
  have hl (n) : 16*W*(t n).R d ≤ (t n).L := by linarith only [(ht n).1]
  have hscale : Scaling d t (𝓝 l.val) := by
    have hlim := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hr
    have hh := hlim.const_add (16*W)
    rw [add_zero] at hh
    refine ⟨hr,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun n => (le_div_iff₀ ((t n).R_pos d)).mpr (hl n)) (fun n => ?_)⟩
    rw [Sample.ratio,div_le_iff₀ ((t n).R_pos d),add_mul,div_mul_cancel₀ _ ((t n).R_pos d).ne']
    linarith only [(ht n).2]
  let K := fun n => (u n).kernel (Ω n)
  let a := fun n => (c n).coeff
  let N := fun n => (c n).blocks
  let S := fun n => (c n).step
  let Q := fun n => scaledFunctional d (K n) (a n) (rate l (t n)) (N n) (S n)
    (fun i => Pi.single i 1)
  have hv n : AdmissibleKernel (K n) := (u n).norm.kernel (u n).unit _
  have hq (n) : 0 ≤ Q n := by
    obtain ⟨_,_,_,hh⟩ := resolve (hv n)
    have ha := (c n).valid.1
    refine add_nonneg (mul_nonneg (sq_nonneg _)
      (hh.lower (hv n) ⟨ha.1.le,ha.2.le.trans (alpha_le_one d)⟩ _ _ _)) ?_
    have := exchange_pos d
    have := rate_pos l (t n)
    positivity
  have hupper := (factors hscale).mul hz
  rw [one_mul] at hupper
  have hup (n) : Q n ≤ factor d l (t n) * z n :=
    (scaled_up d (t n) l (hv n) (c n)).trans (mul_le_mul_of_nonneg_left (hcost n)
      (zero_le_one.trans (le_max_left _ _)))
  have hsc : Scales d (fun n => rate l (t n)) a N S := by
    have hh := cut_scales (fun n => (t n).R_pos d) c
    refine ⟨hh.valid,hh.coefficient,hh.least,?_⟩
    have he := hh.diameter.div (ratio_limit hscale) one_ne_zero
    rw [zero_div] at he
    refine he.congr fun n => ?_
    have := (t n).R_pos d
    have := rate_pos l (t n)
    dsimp only [N,S,Pi.div_apply]
    field_simp
  have he : Tendsto Q atTop (𝓝 (cost (periodic d l) j)) := by
    obtain ⟨B,hB⟩ := hupper.bddAbove_range
    apply tendsto_of_subseq_tendsto
    intro r hr'
    obtain ⟨v,_,hv'⟩ := strictMono_subseq_of_tendsto_atTop hr'
    obtain ⟨b,_,g,hg,hb⟩ := isCompact_Icc.tendsto_subseq (x := Q ∘ r ∘ v)
      (fun n => ⟨hq _,(hup _).trans (hB ⟨_,rfl⟩)⟩)
    have hk := hv'.comp hg
    have hlower := mesh_floor (t := t ∘ (r ∘ v ∘ g)) (A := fun n => K (r (v (g n))))
      (hsc.subseq hk) (fun _ => hv _) (htm.comp hk.tendsto_atTop) hb
    have hhi := le_of_tendsto_of_tendsto hb (hupper.comp hk.tendsto_atTop)
      (Eventually.of_forall fun _ => hup _)
    have heq : b = cost (periodic d l) j :=
      le_antisymm (hhi.trans_eq (((hs j hj).2 l hL).1.symm)) hlower
    exact ⟨v ∘ g,heq ▸ hb⟩
  exact h l rfl ⟨t,u,Ω,c,hscale,htm,he⟩ (fun n => by
    change 4*W*(t n).R d ≤ (t n).L
    linarith [hl n,Nat.cast_nonneg (α := ℝ) (t n).L])

end RoundDrop.Positions.Expanding
