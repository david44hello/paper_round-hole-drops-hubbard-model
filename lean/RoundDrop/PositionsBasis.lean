-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsOrbit
public import RoundDrop.PositionsPurity

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

namespace Path

open HubbardRegion.Discrete
variable {p : Path d j l} {C : ℝ} {f : ℕ → ℕ} {P : Law d l j}
  {T G : HubbardRegion.Field d (Torus d l) j} {r : Torus d l → ℝ}

/-- A competitor confined to the limiting region has no greater volume
price. Equality of the kinetic minimum forces equality of the two phases. -/
lemma Limit.compare (h : p.Limit f P T r) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) (hg : Competitor (periodic d l) G) (ha : phase G ⊆ phase T) :
    share d * energyAt d j ≤ kinetic (periodic d l) G ∧
      (kinetic (periodic d l) G ≤ share d * energyAt d j →
        Minimizes (periodic d l) G ∧ phase G =ᵐ[(periodic d l).vol] phase T) := by
  obtain ⟨F,U,hF⟩ := lift_minimum hs hj hl h.minimum
  have hv := (Size.transport hF.chart hF.minimum.1.1.1 h.minimum.1 hF.copied hF.outside).2.2
  have he : exchangeDensity d.toNat * ((periodic d l).vol (phase T)).toReal =
      (1-share d) * energyAt d j := by
    rw [show 1 - share d = 2 / (d.toReal+2) by cases d <;> norm_num [share,Dim.toReal],← hv]
    exact Size.virial hF.minimum
  have hle := cost_le hg
  have hcost : cost (periodic d l) j = energyAt d j := ((hs j hj).2 l hl).1
  rw [hcost,HubbardRegion.energy] at hle
  have hm := ENNReal.toReal_mono h.minimum.1.2.1 (measure_mono ha)
  have hmul := mul_le_mul_of_nonneg_left hm (exchange_pos d).le
  refine ⟨by linarith only [he,hle,hmul],fun hh => ⟨⟨hg,?_⟩,?_⟩⟩
  · rw [hcost,HubbardRegion.energy]
    linarith only [he,hle,hmul,hh]
  apply ae_eq_of_subset_of_measure_ge ha _ (Ortho.phase_nullMeasurable hg.1.1) h.minimum.1.2.1
  apply (ENNReal.toReal_le_toReal h.minimum.1.2.1 hg.2.1).mp
  apply le_of_mul_le_mul_left _ (exchange_pos d)
  linarith only [he,hle,hh]

def spillAt (p : Path d j l) (T : HubbardRegion.Field d (Torus d l) j) (n : ℕ) :=
  ∫ x in (phase T)ᶜ, pdf (d := d) (s := p.t n) l (p.K n) x ∂(periodic d l).vol

lemma Limit.spill_limit (h : p.Limit f P T r) :
    Tendsto (p.spillAt T ∘ f) atTop (𝓝 0) := by
  have hz : (∫ x in (phase T)ᶜ, r x ∂(periodic d l).vol) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem₀ (Ortho.phase_nullMeasurable h.minimum.1.1.1).compl,
      ae_restrict_of_ae h.phase_eq] with x hx he
    exact le_antisymm (not_lt.mp (fun hh => hx ((Iff.of_eq he).mp hh))) (h.nonneg x)
  rw [← hz]
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun n =>
    (pdf_integrable (s := p.t (f n)) l (p.valid (f n))).integrableOn) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.density_limit
    (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)

def omitted (p : Path d j l) (T : HubbardRegion.Field d (Torus d l) j) (n : ℕ)
    (F : p.Basis n) := outside (periodic d l) (phase T)ᶜ (p.values n F)

lemma omitted_nonneg (p : Path d j l) (T : HubbardRegion.Field d (Torus d l) j) (n : ℕ)
    (F : p.Basis n) : 0 ≤ p.omitted T n F := by
  unfold omitted outside
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- At fixed particle number, charge occupation at any fixed positive
rate. Let the spatial penalty grow slowly and the missing trace vanish. -/
lemma Limit.penalized (h : p.Limit f P T r) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) {e b : ℝ} (hb : 0 < b)
    (hd : ∀ᶠ n in atTop, impurity (p.K (f n)) < e) :
    ∃ z w : ℕ → ℝ, Tendsto z atTop (𝓝 (share d * energyAt d j + b*e)) ∧
      Tendsto w atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∃ F : p.Basis (f n),
        p.bill (f n) F + b*F.loss ≤ z n ∧ p.omitted T (f n) F ≤ w n := by
  have hn (n) : 0 ≤ p.spillAt T (f n) := by
    refine integral_nonneg fun x => ?_
    obtain ⟨_,_,_,hu⟩ := resolve (p.valid (f n))
    unfold Mixture.pdf dens
    rw [hu.diagonal]
    exact mul_nonneg (pow_nonneg (Trial.rate_pos l _).le _)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hu.weights i).1.le (sq_nonneg _))
  obtain ⟨L,hL,hinv,hsmall⟩ := gentle_rate hn h.spill_limit
  let δ := fun n => |(j:ℝ) - particleCount (p.K (f n))|
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,K] using ((p.trace.comp h.mono.tendsto_atTop).const_sub (j:ℝ)).abs
  let z := fun n => (p.kin (f n) (p.K (f n)) + L n * p.spillAt T (f n) + b*e) / (1-δ n)
  have hz : Tendsto z atTop (𝓝 (share d * energyAt d j + b*e)) := by
    simpa [z,Pi.div_def] using (((h.kin_limit hs hj hl).add hsmall).add_const (b*e)).div
      (hδ.const_sub 1) (by norm_num)
  have hw := hinv.mul hz
  rw [zero_mul] at hw
  refine ⟨z,_,hz,hw,?_⟩
  filter_upwards [hd,hδ.eventually_lt_const zero_lt_one] with n he hδn
  have ha := (p.c (f n)).valid.1
  have htr : (j:ℝ) - δ n ≤ particleCount (p.K (f n)) := by
    unfold δ
    linarith only [le_abs_self ((j:ℝ) - particleCount (p.K (f n)))]
  obtain ⟨F,hF⟩ := choose_frame (mesh_periodic d l (p.t (f n)).L) (p.valid (f n))
    ⟨ha.1.le,ha.2.le.trans (alpha_le_one d)⟩ (hL n).le hb.le ⟨abs_nonneg _,hδn⟩ htr
    (phase T)ᶜ (p.c (f n)).blocks (p.c (f n)).step
  have hh : p.bill (f n) F + L n * p.omitted T (f n) F + b*F.loss ≤ z n := by
    apply (le_div_iff₀' (sub_pos.mpr hδn)).mpr
    exact hF.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he.le hb.le))
  refine ⟨F,(add_le_add (le_add_of_nonneg_right
    (mul_nonneg (hL n).le (p.omitted_nonneg T _ F))) le_rfl).trans hh,?_⟩
  exact (le_inv_mul_iff₀ (hL n)).mpr ((le_add_of_nonneg_left (p.bill_nonneg _ F)).trans
    ((le_add_of_nonneg_right (mul_nonneg hb.le F.nonneg)).trans hh))

/-- For every fixed positive tolerance, all sufficiently fine meshes
have a frame close to the minimum and losing at most twice the impurity
budget. A persistent excess of lost charge would strictly lower the energy. -/
lemma Limit.approximate (h : p.Limit f P T r) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) {e : ℝ} (he : 0 < e)
    (hd : ∀ᶠ n in atTop, impurity (p.K (f n)) < e) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ n in atTop, ∃ F : p.Basis (f n), F.loss ≤ 2*e ∧
      p.bill (f n) F ≤ share d * energyAt d j + τ ∧ p.omitted T (f n) F ≤ τ := by
  let b := τ / (2*e)
  have hb : 0 < b := by unfold b; positivity
  have hbe : b*e < τ := by
    unfold b
    field_simp
    linarith
  obtain ⟨z,w,hz,hw,hchoose⟩ := h.penalized hs hj hl hb hd
  by_contra hbad
  have hfreq := (not_eventually.mp hbad).and_eventually (hchoose.and
    ((hz.eventually_lt_const (add_lt_add_right hbe (share d * energyAt d j))).and
      (hw.eventually_lt_const ht)))
  obtain ⟨k,hk,hk'⟩ := extraction_of_frequently_atTop hfreq
  choose F hF using fun n => (hk' n).2.1
  have hu (n) : p.bill (f (k n)) (F n) ≤ z (k n) - b*(2*e) := by
    have hgt : 2*e < (F n).loss := by
      apply lt_of_not_ge
      intro hle
      exact (hk' n).1 ⟨F n,hle,((le_add_of_nonneg_right
        (mul_nonneg hb.le (F n).nonneg)).trans (hF n).1).trans (hk' n).2.2.1.le,
        (hF n).2.trans (hk' n).2.2.2.le⟩
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hgt.le hb.le)).trans (hF n).1)
  have ho : Tendsto (fun n => p.omitted T (f (k n)) (F n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => p.omitted_nonneg _ _ _) (fun n => (hF n).2) (hw.comp hk.tendsto_atTop)
  obtain ⟨_,G,_,hG,ha,hkin,_⟩ := p.basis_compact (h.mono.comp hk) F
    (Ortho.phase_nullMeasurable h.minimum.1.1.1) h.minimum.1.2.1
    ((hz.comp hk.tendsto_atTop).sub_const (b*(2*e))) hu ho
  linarith only [(h.compare hs hj hl hG ha).1,hkin,mul_pos hb he]

/-- The finite projections can be chosen along a subsequence so that
their orbitals converge strongly in L² to a minimizing tuple. This minimizer
has exactly the region identified from the original position law. -/
theorem Limit.select_basis (h : p.Limit f P T r) (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) {e : ℝ} (he : 0 < e)
    (hd : ∀ᶠ n in atTop, impurity (p.K (f n)) < e) :
    ∃ (k : ℕ → ℕ) (F : ∀ n, p.Basis (f (k n))) (G : HubbardRegion.Field d (Torus d l) j),
      StrictMono k ∧ (∀ n, (F n).loss ≤ 2*e) ∧ Minimizes (periodic d l) G ∧
      phase G =ᵐ[(periodic d l).vol] phase T ∧
      ∀ i, StrongL2 (periodic d l).vol (fun n => p.values (f (k n)) (F n) i) (G.value i) := by
  obtain ⟨k,hk,hsub⟩ := choose_increasing _ (fun n => h.approximate hs hj hl he hd (tol_pos n))
  choose F hF using hsub
  have ho : Tendsto (fun n => p.omitted T (f (k n)) (F n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => p.omitted_nonneg _ _ _) (fun n => (hF n).2.2) tol_zero
  have hz := tol_zero.const_add (share d * energyAt d j)
  rw [add_zero] at hz
  obtain ⟨v,G,hv,hG,ha,hkin,hstrong⟩ := p.basis_compact (h.mono.comp hk) F
    (Ortho.phase_nullMeasurable h.minimum.1.1.1) h.minimum.1.2.1 hz
    (fun n => (hF n).2.1) ho
  obtain ⟨hmin,hphase⟩ := (h.compare hs hj hl hG ha).2 hkin
  exact ⟨k ∘ v,fun n => F (v n),G,hk.comp hv,fun n => (hF _).1,hmin,hphase,hstrong⟩

end Path

end RoundDrop.Positions
