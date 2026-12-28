-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsCompact
public import RoundDrop.PositionsLift
public import RoundDrop.Compression

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Discrete
variable {m : ℕ} {C : ℝ}

/-- Lemma 5.1 in mesh coordinates. The side in continuum units may be
changed without changing the lattice samples or the kernels. -/
lemma mesh_floor {t : ℕ → Sample} {a : ℕ → ℝ} {N S : ℕ → ℕ}
    {A : ∀ n, Kernel (Sites d (t n))} {b : ℝ}
    (hs : Scales d (fun n => Trial.rate l (t n)) a N S)
    (hv : ∀ n, AdmissibleKernel (A n))
    (ht : Tendsto (fun n => particleCount (A n)) atTop (𝓝 (m:ℝ)))
    (he : Tendsto (fun n => scaledFunctional d (A n) (a n) (Trial.rate l (t n))
      (N n) (S n) (fun i => Pi.single i 1)) atTop (𝓝 b)) :
    cost (periodic d l) m ≤ b := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : (periodic d l).vol.IsAddRightInvariant := by unfold periodic; dsimp; infer_instance
  let : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  let : (periodic d l).vol.WeaklyRegular := by
    change (volume : Measure (Torus d l)).WeaklyRegular
    infer_instance
  let : SecondCountableTopology (Lp Spinor 2 (periodic d l).vol) := by
    change SecondCountableTopology (Lp Spinor 2 (volume : Measure (Torus d l)))
    infer_instance
  have h := mesh_compact (K := A) (j := m) (setting_periodic d l)
    (fun i => mesh_periodic d l (t i).L) (fun _ => Set.subset_univ _)
  exact compact_lower (h a S N _ _ (fun n => ⟨hv n,hs.valid n⟩)
    ⟨alpha_pos d,le_rfl⟩ hs.coefficient hs.least hs.diameter ht he)

namespace Path

variable (p : Path d j l)

def price (n : ℕ) := exchangeDensity d.toNat * (p.K n).sites.card /
  (Trial.rate l (p.t n)) ^ d.toNat

def kin (n : ℕ) (A : Kernel (Sites d (p.t n))) :=
  Trial.rate l (p.t n) ^ 2 * differenceForm d A (p.c n).coeff
    (p.c n).blocks (p.c n).step (fun i => Pi.single i 1)

lemma kin_nonneg (n : ℕ) (A : Kernel (Sites d (p.t n))) (ha : AdmissibleKernel A) :
    0 ≤ p.kin n A := by
  obtain ⟨_,_,_,h⟩ := resolve ha
  have hc := (p.c n).valid.1
  exact mul_nonneg (sq_nonneg _) (h.lower ha ⟨hc.1.le,hc.2.le.trans (alpha_le_one d)⟩ _ _ _)

variable {p} {f : ℕ → ℕ} {P : Law d l j} {T : HubbardRegion.Field d (Torus d l) j}
  {r : Torus d l → ℝ}

/-- Convergence of the price of the discrete support, by the set limit and
the virial identity applied to a lift. -/
lemma Limit.price_limit (h : p.Limit f P T r) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) :
    Tendsto (p.price ∘ f) atTop (𝓝 ((1-share d) * energyAt d j)) := by
  obtain ⟨F,U,hF⟩ := lift_minimum hs hj hl h.minimum
  have hv := (Size.transport hF.chart hF.minimum.1.1.1 h.minimum.1 hF.copied hF.outside).2.2
  let D := periodic d l
  let A := fun n => sitesRegion (d := d) (s := p.t n) l (p.K n)
  let : IsFiniteMeasure D.vol :=
    ⟨by unfold D; rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  have hm (n) : MeasurableSet (A n) := (mesh_periodic d l (p.t n).L).occupied_meas _
  have ht : Tendsto (fun n => D.vol.real (A (f n))) atTop (𝓝 (D.vol.real (phase T))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.cells_limit
    rw [ENNReal.toReal_zero] at h0
    simp_rw [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      abs_measureReal_sub_le_measureReal_symmDiff (hm (f n)).nullMeasurableSet
        (Ortho.phase_nullMeasurable h.minimum.1.1.1)) h0
  have he : exchangeDensity d.toNat * D.vol.real (phase T) = (1-share d) * energyAt d j := by
    rw [show 1 - share d = 2 / (d.toReal+2) by cases d <;> norm_num [share,Dim.toReal],
      measureReal_def,← hv]
    exact Size.virial hF.minimum
  rw [← he]
  refine (ht.const_mul _).congr fun n => ?_
  have hA : D.vol (A (f n)) =
      ENNReal.ofReal (((p.K (f n)).sites.card:ℝ) / Trial.rate l (p.t (f n)) ^ d.toNat) :=
    (mesh_periodic d l (p.t (f n)).L).occupied_volume _
  have := Trial.rate_pos l (p.t (f n))
  rw [measureReal_def,hA,ENNReal.toReal_ofReal (by positivity),← mul_div_assoc]
  rfl

lemma Limit.kin_limit (h : p.Limit f P T r) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) :
    Tendsto (fun n => p.kin (f n) (p.K (f n))) atTop (𝓝 (share d * energyAt d j)) := by
  have ht := (p.energy.comp h.mono.tendsto_atTop).sub (h.price_limit hs hj hl)
  rw [((hs j hj).2 l hl).1,show cost (whole d) j - (1-share d)*energyAt d j =
    share d * energyAt d j by unfold energyAt; ring] at ht
  refine ht.congr fun n => ?_
  exact add_sub_cancel_right _ _

/-- Rescale the continuum torus by (m/j)^(1/d). The required minimum
side then scales exactly with m, even at equality in the size bound. -/
theorem scaled_floor (p : Path d j l) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) (hm : 1 ≤ m)
    {k : ℕ → ℕ} (hk : StrictMono k) {q v : ℝ}
    (A : ∀ n, Kernel (Sites d (p.t (k n)))) (ha : ∀ n, AdmissibleKernel (A n))
    (hc : ∀ n, (A n).sites = (p.K (k n)).sites)
    (ht : Tendsto (fun n => particleCount (A n)) atTop (𝓝 (m:ℝ)))
    (hq : Tendsto (fun n => p.kin (k n) (A n)) atTop (𝓝 q))
    (hv : Tendsto (p.price ∘ k) atTop (𝓝 v)) (hb : kappaConst d * m ≤ energyAt d m) :
    (kappaConst d * j - v) * ((m:ℝ)/j) ^ gammaPower d ≤ q := by
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let x := (m:ℝ) / j
  have hx : 0 < x := div_pos hm' hj'
  let w := x ^ (1/d.toReal)
  have hw : 0 < w := Real.rpow_pos_of_pos hx _
  have he : w ^ d.toNat = x := scale_pow hx.le d
  let L : Period := ⟨l.val * w,mul_pos l.property hw⟩
  have hL : spanScale d C m ≤ L.val := by
    have h : spanScale d C j * w = spanScale d C m := by
      unfold spanScale w x
      rw [Real.div_rpow hm'.le hj'.le,mul_assoc,mul_div_cancel₀ _
        (Real.rpow_pos_of_pos hj' _).ne']
    exact h.symm.trans_le (mul_le_mul_of_nonneg_right hl hw.le)
  have hrate (s : Sample) : Trial.rate L s = Trial.rate l s / w := by
    unfold Trial.rate L
    exact div_mul_eq_div_div _ _ _
  have hs' := p.scales.subseq hk
  have hnew : Scales d (fun n => Trial.rate L (p.t (k n))) (fun n => (p.c (k n)).coeff)
      (fun n => (p.c (k n)).blocks) (fun n => (p.c (k n)).step) := by
    refine ⟨hs'.valid,hs'.coefficient,hs'.least,?_⟩
    have hh := hs'.diameter.mul_const w
    rw [zero_mul] at hh
    refine hh.congr fun n => ?_
    rw [hrate,div_div_eq_mul_div,div_mul_eq_mul_div]
    rfl
  have hlim := (hq.div_const (w^2)).add (hv.mul_const x)
  have he' : kappaConst d * m ≤ q/w^2 + v*x := by
    refine hb.trans (le_trans (((hs m hm).2 L hL).1.ge) (mesh_floor
      (t := fun n => p.t (k n)) (A := A) hnew ha ht ?_))
    refine hlim.congr fun n => ?_
    simp only [Function.comp_apply,kin,price,scaledFunctional,hrate,hc,div_pow,he,
      div_div_eq_mul_div]
    ring
  have hw2 : w^2 = x ^ (2/d.toReal) := by
    rw [sq]
    unfold w
    rw [← Real.rpow_add hx,show 1/d.toReal+1/d.toReal = 2/d.toReal by ring]
  have hxj : x * j = m := div_mul_cancel₀ _ hj'.ne'
  have hsub : (kappaConst d * j - v)*x ≤ q/w^2 := by
    rw [sub_mul,mul_assoc,mul_comm (j:ℝ),hxj]
    linarith only [he']
  rw [gammaPower,Real.rpow_add hx,Real.rpow_one,← hw2,← mul_assoc]
  exact (le_div_iff₀ (by positivity : 0 < w^2)).mp hsub

end Path

end RoundDrop.Positions
