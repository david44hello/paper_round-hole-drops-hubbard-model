-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsWindow

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

namespace Window
open HubbardSurface.Sec1 HubbardRegion.Discrete
variable {C w : ℝ} {c y : Space d}

open Trial
variable {t : ℕ → Sample}

def mesh (d : Dim) (j : ℕ) (s : Sample) := stretch d j * s.R d

lemma mesh_pos (s : Sample) (hj : 1 ≤ j) : 0 < mesh d j s :=
  mul_pos (stretch_pos d hj) (s.R_pos d)

open Classical in
def sampleSet (l : Period) (s : Sample) (j : ℕ) (y : Space d) (A : Set (Space d)) :=
  Finset.univ.filter fun x : Sites d s =>
    sitePoint d s x ∈ mapPoint s (rate l s • y) (mesh d j s) '' A

lemma mem_sample {x : Sites d s} {A : Set (Space d)} :
    x ∈ sampleSet l s j y A ↔
      sitePoint d s x ∈ mapPoint s (rate l s • y) (mesh d j s) '' A := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

def pull (l : Period) (s : Sample) (j : ℕ) (y : Space d) (A : Set (Space d)) :=
  (fun u => (periodic d l).cover (stretch d j • u + y)) ⁻¹'
    cells d l s (sampleSet l s j y A)

lemma pull_meas (l : Period) (s : Sample) (j : ℕ) (y : Space d) (A : Set (Space d)) :
    MeasurableSet (pull l s j y A) :=
  (cells_meas _).preimage ((Growth.torus_atlas d l).cont.comp
    (show Continuous (fun u : Space d => stretch d j • u + y) by fun_prop)).measurable

lemma ref_eq (s : Sample) (hj : 1 ≤ j) (A : Set (Space d)) :
    reference d l j s y (sampleSet l s j y A) =
      rhoStarConst d * (j:ℝ) * weight d (pull l s j y A) := by
  have hw := stretch_pos d hj
  have he : (periodic d l).cover ⁻¹' cells d l s (sampleSet l s j y A) ∩ dropBall d j y =
      {x | (stretch d j)⁻¹ • (x-y) ∈ pull l s j y A ∩ referenceBall d} := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,dropBall,referenceBall,pull,
      affine_pull hw,smul_inv_smul₀ hw.ne',sub_add_cancel]
  rw [reference,he,vol_affine _ hw,
    show stretch d j ^ d.toNat = (j:ℝ) from scale_pow (Nat.cast_nonneg _) d,weight,mul_assoc]

lemma site_wrap (s : Sample) (v : Lattice d) :
    sitePoint d s (wrap d s.L v) = (periodic d (side s)).cover (vec v) := by
  have hr : rate (side s) s = 1 := div_self (side s).property.ne'
  have h := embed_wrap (side s) s v
  rw [hr,inv_one,one_smul] at h
  refine Eq.trans ?_ h
  funext a
  let x := wrap d s.L v
  change (((x a).val : ℝ) : AddCircle (side s).val) =
    ↑((s.L:ℝ) * (x a).val / s.L)
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]

def approx (l : Period) (s : Sample) (j : ℕ) (y u : Space d) :=
  (rate l s / s.R d / stretch d j) • (anchor (rate l s) (stretch d j • u + y) - y)

lemma approx_eq (s : Sample) (hj : 1 ≤ j) (u : Space d) :
    mapPoint s (rate l s • y) (mesh d j s) (approx l s j y u) =
      sitePoint d s (plocate d l s.L ((periodic d l).cover (stretch d j • u + y))) := by
  have hr := rate_pos l s
  have hw := stretch_pos d hj
  have hR := s.R_pos d
  have hm : mesh d j s * (rate l s / s.R d / stretch d j) = rate l s := by
    unfold mesh
    field_simp
  rw [mapPoint,approx,smul_smul,hm,smul_sub,sub_add_cancel,anchor,smul_inv_smul₀ hr.ne',
    plocate_cover,site_wrap]
  rfl

lemma ratio_limit (ht : Scaling d t (𝓝 l.val)) :
    Tendsto (fun n => rate l (t n) / (t n).R d) atTop (𝓝 1) := by
  simp_rw [rate,div_right_comm _ l.val]
  simpa only [div_self l.property.ne',Sample.ratio] using ht.2.div_const l.val

lemma approx_limit (hj : 1 ≤ j) (ht : Scaling d t (𝓝 l.val)) (y u : Space d) :
    Tendsto (fun n => approx l (t n) j y u) atTop (𝓝 u) := by
  have hL : Tendsto (fun n => (t n).L) atTop atTop :=
    tendsto_atTop.mpr (side_eventually_large ht)
  have hr : Tendsto (fun n => rate l (t n)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hL).atTop_div_const l.property
  have h := ((ratio_limit ht).div_const (stretch d j)).smul
    ((anchor_limit (fun n => rate_pos l (t n)) hr (stretch d j • u + y)).sub_const y)
  rw [add_sub_cancel_right,one_div,inv_smul_smul₀ (stretch_pos d hj).ne'] at h
  exact h

lemma reference_limit (hj : 1 ≤ j) (ht : Scaling d t (𝓝 l.val))
    (hl : ∀ n, mesh d j (t n) * (2*radius d) ≤ (t n).L / 2)
    (y : Space d) {A : Set (Space d)} (hm : MeasurableSet A) (ha : A ⊆ domain d)
    (hf : volume (frontier A) = 0) :
    Tendsto (fun n => reference d l j (t n) y (sampleSet l (t n) j y A)) atTop
      (𝓝 (rhoStarConst d * (j:ℝ) * weight d A)) := by
  classical
  let B := referenceBall d
  let P := fun n => pull l (t n) j y A
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hu : Integrable (B.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff hB).mpr (integrableOn_const measure_ball_ne_top)
  have he : ∀ᵐ u ∂volume, ∀ᶠ n in atTop, u ∈ A ∩ B ↔ u ∈ P n ∩ B := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ frontier A from
      by simp only [ae_iff,not_not]; exact hf] with u hfr
    by_cases hb : u ∈ B
    · have hlim := approx_limit hj ht y u
      have hdom : u ∈ domain d := Metric.ball_subset_ball
        (by linarith [radius_pos (rhoStarConst_pos d)] : radius d ≤ 2*radius d) hb
      have he : ∀ᶠ n in atTop, u ∈ A ↔ approx l (t n) j y u ∈ A := by
        by_cases hu' : u ∈ A
        · exact (hlim.eventually (mem_interior_iff_mem_nhds.mp
            ((mem_interior_iff_notMem_frontier hu').mpr hfr))).mono fun _ hx => iff_of_true hu' hx
        have hc : u ∉ closure A := fun h => hfr ⟨h,fun h' => hu' (interior_subset h')⟩
        exact (hlim.eventually (isClosed_closure.isOpen_compl.mem_nhds hc)).mono fun _ hx =>
          iff_of_false hu' (fun h => hx (subset_closure h))
      filter_upwards [he,hlim.eventually (Metric.isOpen_ball.mem_nhds hdom)] with n hn hn'
      have hm' : u ∈ P n ↔ mapPoint (t n) (rate l (t n) • y) (mesh d j (t n))
          (approx l (t n) j y u) ∈ mapPoint (t n) (rate l (t n) • y) (mesh d j (t n)) '' A := by
        rw [approx_eq _ hj]
        exact mem_sample
      rw [Set.mem_inter_iff,Set.mem_inter_iff,hm',hn]
      refine and_congr_left' ⟨fun h => ⟨_,h,rfl⟩,?_⟩
      rintro ⟨v,hv,he'⟩
      exact (injective_on _ (mesh_pos _ hj) (hl n) (ha hv) hn' he') ▸ hv
    exact Eventually.of_forall fun _ => by simp [hb]
  let one := fun _ : Space d => (1:ℝ)
  have hlim : Tendsto (fun n => ∫ x, (P n ∩ B).indicator one x) atTop
      (𝓝 (∫ x, (A ∩ B).indicator one x)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => aestronglyMeasurable_const.indicator ((pull_meas _ _ _ _ _).inter hB)) hu ?_ ?_
    · intro n
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ B <;> by_cases hw : x ∈ P n <;> simp [Set.indicator,hx,hw,one]
    filter_upwards [he] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    by_cases hh : x ∈ A ∩ B
    · rw [Set.indicator_of_mem hh,Set.indicator_of_mem (hn.mp hh)]
    rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem (mt hn.mpr hh)]
  have hp (n) : MeasurableSet (P n) := pull_meas _ _ _ _ _
  simp only [one,integral_indicator_const _ (hm.inter hB),smul_eq_mul,mul_one] at hlim
  have hv : Tendsto (fun n => volume.real (P n ∩ B)) atTop (𝓝 (volume.real (A ∩ B))) := by
    refine hlim.congr fun n => ?_
    rw [integral_indicator_const _ ((hp n).inter hB),smul_eq_mul,mul_one]
  simp_rw [fun n => ref_eq (y := y) (l := l) (t n) hj A]
  exact hv.const_mul _

end Window
end RoundDrop.Positions
