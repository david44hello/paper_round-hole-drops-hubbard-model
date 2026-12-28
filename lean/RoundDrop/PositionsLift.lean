-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Event
public import HubbardRegion.Size.Transfer

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Closure HubbardRegion.Size

/-- The chart in F's unrolling argument also contains the open ball of half
the period. This allows the cube bound in ContinuumSize to be used directly. -/
lemma half_chart (p : Space d) (l : Period) :
    ∃ U, Density.Domain (periodic d l) U ∧ Metric.ball p (l.val/2) ⊆ U := by
  let b := fun a => p a - l.val/2
  let I : Set (Fin d.toNat → ℝ) := Set.univ.pi (fun a => Set.Ioo (b a) (b a + l.val))
  let U : Set (Space d) := WithLp.ofLp ⁻¹' I
  have ho : IsOpen I := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have h := (PiLp.volume_preserving_ofLp (Fin d.toNat)).restrict_preimage ho.measurableSet
  have hc (a) : MeasurePreserving ((↑) : ℝ → AddCircle l.val)
      (volume.restrict (Set.Ioo (b a) (b a + l.val))) volume := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact AddCircle.measurePreserving_mk _ _
  have hp := measurePreserving_pi _ _ hc
  have he : (volume : Measure (Fin d.toNat → ℝ)).restrict I =
      Measure.pi (fun a => volume.restrict (Set.Ioo (b a) (b a + l.val))) :=
    Measure.restrict_pi_pi (fun _ => volume) _
  rw [he] at h
  refine ⟨U, ⟨⟨ho.preimage (PiLp.continuous_ofLp 2 _), hp.comp h⟩, ?_,
    (Density.flat d l).openMap,(Density.flat d l).locallyFinite⟩, ?_⟩
  · intro x hx y hy hxy
    ext a
    have hx' : x a ∈ Set.Ioc (b a) (b a + l.val) :=
      Set.Ioo_subset_Ioc_self (hx a (Set.mem_univ a))
    have hy' : y a ∈ Set.Ioc (b a) (b a + l.val) :=
      Set.Ioo_subset_Ioc_self (hy a (Set.mem_univ a))
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx' hy').mp (congrFun hxy a)
  · intro x hx a _
    rw [Metric.mem_ball,dist_eq_norm] at hx
    have ha := (PiLp.norm_apply_le (x-p) a).trans_lt (hx)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at ha
    change x a ∈ Set.Ioo (p a - l.val / 2) (p a - l.val / 2 + l.val)
    constructor <;> linarith [l.property]


lemma lift_cube {W : ℝ} {A : Set (Torus d l)}
    (hc : InCube (d := d) (l := l) A (W/4)) (hw : W ≤ l.val) :
    ∃ p : Space d, A ⊆ (periodic d l).cover '' Metric.ball p (l.val/4) := by
  obtain ⟨y,hy⟩ := hc
  obtain ⟨p,hp⟩ := (Growth.torus_atlas d l).onto y
  refine ⟨p,fun x hx => ?_⟩
  let v : Space d := WithLp.toLp 2 fun a =>
    ((AddCircle.equivIco l.val (-(l.val/2))) (x a - y a)).val
  have he (a) : (v a : AddCircle l.val) = x a - y a := AddCircle.coe_equivIco
  refine ⟨v+p,?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right]
    have hl := l.property
    have hb : ‖v‖ ≤ Real.sqrt d.toNat * (l.val/8) := by
      apply Trial.coord_size (by positivity)
      intro a
      have hi : v a ∈ Set.Ico (-(l.val/2)) (-(l.val/2)+l.val) :=
        ((AddCircle.equivIco l.val (-(l.val/2))) (x a - y a)).property
      have hm : |v a| ≤ |l.val| / 2 := by
        rw [abs_of_pos hl,abs_le]
        exact ⟨hi.1,by linarith [hi.2]⟩
      have h := hy x hx a
      rw [dist_eq_norm,← he,(AddCircle.norm_coe_eq_abs_iff l.val hl.ne').mpr hm] at h
      linarith
    have ht : Real.sqrt d.toNat < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      cases d <;> norm_num [Dim.toNat]
    exact hb.trans_lt ((mul_lt_mul_of_pos_right ht (by positivity : 0 < l.val / 8)).trans_eq
      (by ring))
  · funext a
    have hy' : (p a : AddCircle l.val) = y a := congrFun hp a
    change ((↑((v+p) a)) : AddCircle l.val) = x a
    rw [PiLp.add_apply,AddCircle.coe_add,he,hy',sub_add_cancel]

variable {U : Set (Space d)} {T : HubbardRegion.Field d (Torus d l) j}

/-- F's cutoff argument on the wider chart. It uses only the open quarter
ball bound, including for the support of a minimizer touching the cube faces. -/
lemma wide_cut (hj : 1 ≤ j) (hf : Minimizes (periodic d l) T) {p : Space d}
    (hs : HubbardRegion.support (periodic d l) T ⊆ (periodic d l).cover '' Metric.ball p (l.val/4))
    (hU : Density.Domain (periodic d l) U) (hb : Metric.ball p (l.val/2) ⊆ U) :
    ∃ F : HubbardRegion.Field d (Space d) j, SobolevTuple (whole d) F ∧
      (∀ᵐ x ∂volume.restrict U, copyAt F T x) ∧
      ∀ x ∉ U, (∀ i, F.value i x = 0) ∧ (∀ i a, F.grad i a x = 0) := by
  have hl := l.property
  obtain ⟨_,_,hsmooth⟩ := Growth.ball_bump d
  obtain ⟨a,ha,hc,hsu,_,hone,_⟩ := hsmooth p (l.val/2) (by positivity)
  let D := periodic d l
  refine ⟨_,Variation.cut_lift hf.1.1.1 ha hc,?_,?_⟩
  · have hT := ((theorem_1_2 d).1 j hj).2 l T hf
    have hv : Vanish D.vol T := vanish_of_components (D := D)
      (fun i b => chart_zero hU.chart (hf.1.1.1 i).1 ((hf.1.1.1 i).2 b).1
        (interior_zero hU.chart.1 (lift_interior hU.chart hf.1.1.1) i b))
    have hq := hU.chart.2.quasiMeasurePreserving.ae (hv.and hT.2.2.symm)
    filter_upwards [hq,ae_restrict_mem hU.chart.1.measurableSet] with x hx hxU
    by_cases h : D.cover x ∈ phase T
    · obtain ⟨y,hy,he⟩ := hs ((Iff.of_eq hx.2).mp h)
      have hi : y ∈ Metric.ball p (l.val/2 / 2) :=
        Metric.ball_subset_ball (by linarith) hy
      have hxy : y = x := hU.inj (hb (Metric.ball_subset_ball (by linarith) hi)) hxU he
      subst y
      have hloc : a =ᶠ[𝓝 x] fun _ => 1 :=
        Eventually.mono (Metric.isOpen_ball.mem_nhds hi) (fun _ hx => hone _ hx)
      have hd : fderiv ℝ a x = 0 := by rw [hloc.fderiv_eq]; simp
      simp [copyAt,Cutoff.trim,Closure.lift,hone x hi,hd]
    have hn := zero_off_phase T h
    have hg : ∀ i b, T.grad i b (D.cover x) = 0 := hx.1 h
    simp only [copyAt,Cutoff.trim,Closure.lift,Function.comp_apply,← show D = periodic d l from rfl,
      hn,hg,smul_zero,add_zero,implies_true,true_and]
  intro x hx
  have hz : x ∉ tsupport a := fun he => hx (hb (hsu he))
  simp [Cutoff.trim,image_eq_zero_of_notMem_tsupport hz,fderiv_of_notMem_tsupport ℝ hz]

/-- A copy retains more than the equality of the costs and volumes.
The values and gradients agree almost everywhere in the same chart. -/
structure Lift (T : HubbardRegion.Field d (Torus d l) j) (F : Tuple d j)
    (U : Set (Space d)) : Prop where
  chart : Density.Domain (periodic d l) U
  copied : ∀ᵐ x ∂volume.restrict U, copyAt F T x
  outside : ∀ x ∉ U, (∀ i, F.value i x = 0) ∧ (∀ i a, F.grad i a x = 0)
  minimumT : Minimizes (periodic d l) T
  minimum : Minimizes (whole d) F

theorem lift_minimum {C : ℝ} (hs : ContinuumSize d C) (hj : 1 ≤ j)
    (hl : spanScale d C j ≤ l.val) (ht : Minimizes (periodic d l) T) :
    ∃ F U, Lift T F U := by
  obtain ⟨he,hh⟩ := (hs j hj).2 l hl
  obtain ⟨p,hp⟩ := lift_cube (hh T ht).1 hl
  obtain ⟨U,hU,hb⟩ := half_chart p l
  obtain ⟨G,hg,hc,hz⟩ := wide_cut hj ht hp hU hb
  obtain ⟨hG,heq,_⟩ := transport hU hg ht.1 hc hz
  exact ⟨G,U,hU,hc,hz,ht,hG,heq.trans (ht.2.trans he)⟩

/-- The support of the periodic minimizer is contained in the image of
every open ball containing the support of its lift. -/
theorem Lift.ball {F : Tuple d j} (h : Lift T F U) (hj : 1 ≤ j)
    {y : Space d} {b : ℝ} (hb : HubbardRegion.support (whole d) F ⊆ Metric.ball y b) :
    HubbardRegion.support (periodic d l) T ⊆ (periodic d l).cover '' Metric.ball y b := by
  let D := periodic d l
  let A := HubbardRegion.support (whole d) F
  let B := HubbardRegion.support D T
  have hA : IsCompact A := (isCompact_closedBall y b).of_isClosed_subset
    Measure.isClosed_support (hb.trans Metric.ball_subset_closedBall)
  have hB : IsClosed B := Measure.isClosed_support
  have hc := (hA.image (Growth.torus_atlas d l).cont).isClosed
  have ht := (theorem_1_2 d).1 j hj
  have ha : A =ᵐ[volume] phase F := (ht.1 F h.minimum).2.2
  have he : B =ᵐ[D.vol] phase T := (ht.2 l T h.minimumT).2.2
  have hp := h.chart.chart.2
  have hm : ∀ᵐ z ∂D.vol, z ∈ B → z ∈ D.cover '' A := by
    change ∀ᵐ z ∂(periodic d l).vol, z ∈ B → z ∈ D.cover '' A
    rw [← hp.map_eq]
    refine (ae_map_iff hp.measurable.aemeasurable ?_).mpr ?_
    · simp only [imp_iff_not_or]
      exact hB.measurableSet.compl.union hc.measurableSet
    filter_upwards [hp.quasiMeasurePreserving.ae he,ae_restrict_of_ae ha,h.copied] with x hx hx' hv
    intro hmem
    have hpos : 0 < density T (D.cover x) := (Iff.of_eq hx).mp hmem
    refine ⟨x,(Iff.of_eq hx').mpr ?_,rfl⟩
    change 0 < density F x
    rw [copy_density hv]
    exact hpos
  refine Set.Subset.trans ?_ (Set.image_mono (f := D.cover) hb)
  apply Measure.support_subset_of_isClosed hc
  refine (ae_restrict_iff hc.measurableSet).mpr ?_
  filter_upwards [he,hm] with x hx hmem
  exact fun hx' => hmem ((Iff.of_eq hx).mpr hx')

end RoundDrop.Positions
