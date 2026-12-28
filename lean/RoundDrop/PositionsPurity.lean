-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsScale
public import RoundDrop.PositionsSplit
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardSurface.Sec1

/-- The gain in the lower bounds for j+m and j-m dominates the sublinear
error when m is a fixed small fraction of j. -/
lemma strict_gap (hb : SurfaceOrder d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ m < j ∧ (m:ℝ) ≤ ε*j ∧
      let a := kappaConst d*j - (1-share d)*energyAt d j
      let q := share d * energyAt d j
      q+q < a*((↑(j+m):ℝ)/j)^gammaPower d + a*((↑(j-m):ℝ)/j)^gammaPower d := by
  let δ := min (ε/2) (1/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 2*δ ≤ ε := by linarith [show δ ≤ ε/2 from min_le_left _ _]
  have hd1 : 2*δ < 1 := by linarith [show δ ≤ 1/4 from min_le_right _ _]
  obtain ⟨c,hc,ht⟩ := tangent d
  let b := 1+c*δ*δ
  have he := bulk_limit hb
  have ha := (he.const_mul (1-share d)).const_sub (kappaConst d)
  have hk := kappaConst_pos d
  have hs := share_pos d
  have hpos : 0 < kappaConst d - (1-share d)*kappaConst d := by
    linarith only [mul_pos hs hk]
  have hlt : share d * kappaConst d < (kappaConst d - (1-share d)*kappaConst d)*b := by
    have h1 : 1 < b := lt_add_of_pos_right _ (by positivity)
    linarith only [mul_lt_mul_of_pos_left h1 hpos]
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/δ))
  filter_upwards [eventually_ge_atTop 1,hlarge,ha.eventually_const_lt hpos,
    (he.const_mul (share d)).eventually_lt (ha.mul_const b) hlt] with j hj hδ ha' ht'
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hx : 1 ≤ δ * (j:ℝ) := (div_le_iff₀' hd).mp hδ
  let m := ⌈δ * (j:ℝ)⌉₊
  have hlo : δ * (j:ℝ) ≤ m := Nat.le_ceil _
  have hhi : (m:ℝ) ≤ 2*δ*j := by
    have h : (m:ℝ) < δ*j + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm : m < j := by
    exact_mod_cast (hhi.trans_lt ((mul_lt_mul_of_pos_right hd1 hj').trans_eq (one_mul _)))
  let t := (m:ℝ)/j
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := (div_le_one hj').mpr (Nat.cast_le.mpr hm.le)
  have hdt : δ ≤ t := (le_div_iff₀ hj').mpr hlo
  have hplus := ht (1+t) (by positivity)
  have hminus := ht (1-t) (by linarith)
  rw [add_sub_cancel_left,abs_of_nonneg ht0,min_eq_right ht1] at hplus
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg ht0,min_eq_right ht1] at hminus
  have hsum : b+b ≤ (1+t)^gammaPower d + (1-t)^gammaPower d := by
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdt 2) hc.le
    unfold b
    linarith only [hsq,hplus,hminus]
  refine ⟨m,by exact_mod_cast hx.trans hlo,hm,hhi.trans
    (mul_le_mul_of_nonneg_right hd' hj'.le),?_⟩
  let a := kappaConst d*j - (1-share d)*energyAt d j
  have hpa : 0 < a := by
    convert mul_pos ha' hj' using 1
    dsimp [a]
    field_simp
  have hq : share d * energyAt d j < a*b := by
    convert mul_lt_mul_of_pos_right ht' hj' using 1
    · field_simp
    · dsimp [a]
      field_simp
  have h1 : ((↑(j+m):ℝ)/j) = 1+t := by
    rw [Nat.cast_add,add_div,div_self hj'.ne']
  have h2 : ((↑(j-m):ℝ)/j) = 1-t := by
    rw [Nat.cast_sub hm.le,sub_div,div_self hj'.ne']
  dsimp only
  rw [h1,h2]
  conv_rhs => rw [← mul_add]
  exact lt_of_lt_of_le ((add_lt_add hq hq).trans_eq (mul_add a b b).symm)
    (mul_le_mul_of_nonneg_left hsum hpa.le)

namespace Path

variable {p : Path d j l} {C : ℝ} {m : ℕ} {f : ℕ → ℕ} {P : Law d l j}
  {T : HubbardRegion.Field d (Torus d l) j} {r : Torus d l → ℝ}

/-- If the trace defect stays above m, split the one-body matrix into two
admissible variations. Their traces tend to j+m and j-m, their kinetic
energies add exactly, and their measured sets are unchanged. -/
lemma Limit.split_bound (h : p.Limit f P T r) (hs : ContinuumSize d C)
    (hj : 1 ≤ j) (hl : spanScale d C j ≤ l.val) (hb : SurfaceOrder d)
    (hm : 1 ≤ m) (hmj : m < j)
    (hbad : ∃ᶠ n in atTop, (m:ℝ) ≤ impurity (p.K (f n))) :
    let a := kappaConst d*j - (1-share d)*energyAt d j
    let q := share d * energyAt d j
    a*((↑(j+m):ℝ)/j)^gammaPower d + a*((↑(j-m):ℝ)/j)^gammaPower d ≤ q+q := by
  obtain ⟨g,hg,hlarge⟩ := extraction_of_frequently_atTop hbad
  let k := f ∘ g
  have hk : StrictMono k := h.mono.comp hg
  let u := fun n => (m:ℝ) / impurity (p.K (k n))
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hd (n) : 0 < impurity (p.K (k n)) := hm'.trans_le (hlarge n)
  have hu (n) : |u n| ≤ 1 := by
    rw [abs_of_pos (div_pos hm' (hd n))]
    exact (div_le_one (hd n)).mpr (hlarge n)
  let A := fun n => vary (p.K (k n)) (u n)
  let B := fun n => vary (p.K (k n)) (-u n)
  have ha (n) : AdmissibleKernel (A n) := vary_valid (p.valid _) (hu n)
  have hb' (n) : AdmissibleKernel (B n) :=
    vary_valid (p.valid _) (by rw [abs_neg]; exact hu n)
  have hta : Tendsto (fun n => particleCount (A n)) atTop (𝓝 ((j+m:ℕ):ℝ)) := by
    rw [Nat.cast_add]
    refine ((p.trace.comp hk.tendsto_atTop).add_const (m:ℝ)).congr fun n => ?_
    simp only [Function.comp_apply,A,count_vary,u,div_mul_cancel₀ _ (hd n).ne']
    rfl
  have htb : Tendsto (fun n => particleCount (B n)) atTop (𝓝 ((j-m:ℕ):ℝ)) := by
    rw [Nat.cast_sub hmj.le]
    refine ((p.trace.comp hk.tendsto_atTop).sub_const (m:ℝ)).congr fun n => ?_
    simp only [Function.comp_apply,B,count_vary,neg_mul,u,div_mul_cancel₀ _ (hd n).ne',
      sub_eq_add_neg]
    rfl
  let X := fun n => p.kin (k n) (A n)
  let Y := fun n => p.kin (k n) (B n)
  let q := share d * energyAt d j
  have he := (h.kin_limit hs hj hl).comp hg.tendsto_atTop
  have hxy : Tendsto (fun n => X n + Y n) atTop (𝓝 (q+q)) := by
    refine (he.add he).congr fun n => ?_
    simp only [Function.comp_apply,X,Y,A,B,k,kin,← mul_add,form_vary]
  obtain ⟨M,hM⟩ := hxy.bddAbove_range
  have hxm (n) : X n ∈ Set.Icc 0 M :=
    ⟨p.kin_nonneg _ _ (ha n),(le_add_of_nonneg_right
      (p.kin_nonneg _ _ (hb' n))).trans (hM ⟨n,rfl⟩)⟩
  obtain ⟨x,_,v,hv,hx⟩ := isCompact_Icc.tendsto_subseq hxm
  have hy : Tendsto (Y ∘ v) atTop (𝓝 (q+q-x)) := by
    refine ((hxy.comp hv.tendsto_atTop).sub hx).congr fun n => ?_
    exact add_sub_cancel_left _ _
  have hvol := (h.price_limit hs hj hl).comp (hg.comp hv).tendsto_atTop
  obtain ⟨_,_,hord⟩ := hb
  have hp := p.scaled_floor hs hj hl (m := j+m) (by omega) (hk.comp hv) (fun n => A (v n))
    (fun _ => ha _) (fun _ => rfl) (hta.comp hv.tendsto_atTop) hx hvol (hord _ (by omega)).1
  have hn := p.scaled_floor hs hj hl (m := j-m) (by omega) (hk.comp hv) (fun n => B (v n))
    (fun _ => hb' _) (fun _ => rfl) (htb.comp hv.tendsto_atTop) hy hvol (hord _ (by omega)).1
  exact (add_le_add hp hn).trans_eq (add_sub_cancel _ _)

/-- Uniform sublinear impurity in the iterated order of limits. This
quantity concerns the truncated kernel, whose trace deficit tends to zero.
No choice of continuum eigenbasis is required. -/
theorem purity (hs : ContinuumSize d C) (hb : SurfaceOrder d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ (l : Period), spanScale d C j ≤ l.val →
      ∀ (p : Path d j l) f P T r, p.Limit f P T r →
        ∀ᶠ n in atTop, impurity (p.K (f n)) < ε*j := by
  filter_upwards [eventually_ge_atTop 1,strict_gap hb hε] with j hj hgap
  intro l hl p f P T r h
  obtain ⟨m,hm,hmj,hsmall,hstrict⟩ := hgap
  by_contra hn
  apply hstrict.not_ge
  refine h.split_bound hs hj hl hb hm hmj ?_
  exact fun hgood => hn (hgood.mono fun _ hx => lt_of_not_ge fun hh => hx (hsmall.trans hh))

end Path

end RoundDrop.Positions
