-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SplicePatch

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open HubbardSurface.Sec1
open scoped Classical
variable {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d} {w : ℝ}
  {G : Frame d Coeff} {K : NNReal}

lemma charge_int (hu : u.IsState) (θ : Cutoff) (Q : Window d) (hw : 1 ≤ w) :
    Integrable (charge hu (Q.cut θ w)) volume := by
  obtain ⟨L,hl⟩ := cut_lip θ Q hw
  have hf := (source_sobolev hu u.spin).cut hl (cut_range θ Q w)
  have hr : Integrable (raw (start hu θ Q w)) volume := by
    refine integrable_finsetSum _ fun a _ => ?_
    have ha := hf.grad a
    refine ((ha.integrable_norm_pow (p := 2) (by decide)).const_mul (2:ℝ)).mono'
      (continuous_sq.comp_aestronglyMeasurable ha.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_pos _)]
    exact sq_le _
  have hd : Integrable (fun x => Q.cut θ w x^2 * u.D₂ x) volume := by
    refine hu.normal_integral.1.bdd_mul (c := 1) (hl.continuous.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (cut_range θ Q w x).1 (cut_range θ Q w x).2
  have hi : Integrable (fun x => priced (start hu θ Q w) (localLine u x) x) volume := by
    refine (hr.sub (hd.const_mul (1-alpha d))).congr ?_
    filter_upwards [cut_perp hu (Q.cut θ w)] with x hx
    exact sub_eq_of_eq_add hx
  have hm : Integrable (fun x => Q.cut θ w x ^ 2 * u.rho x) volume :=
    (Frame.rho_int hf).congr (start_mass hu θ Q w)
  have ho : Integrable (u.occupied.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ hu.occ).mpr (integrableOn_const hu.measure)
  refine (hi.sub (hm.const_mul (kappaConst d))).add (ho.bdd_mul (c := ‖aCost d‖)
    (continuous_const.mul (hl.continuous.pow 2)).aestronglyMeasurable ?_)
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (cut_range θ Q w x).1 (cut_range θ Q w x).2)

lemma charge_inside (hu : u.IsState) (θ : Cutoff) (Q : Window d) (hw : 1 ≤ w) :
    u.cutoffEnergy (Q.cut θ w) = ∫ x in Q.inside w, charge hu (Q.cut θ w) x := by
  rw [cutoff_eq hu]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have he : Q.depth x < w := by
    have : ¬ -4*w < Q.depth x := hx
    linarith
  have hg := (start_zero hu θ hw he).2
  change priced (start hu θ Q w) (localLine u x) x - _ + _ = _
  simp only [priced,hg,cut_zero θ hw he.le,costSq]
  simp [sq]

lemma inside_ne (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) :
    volume (Q.inside w) ≠ ⊤ := by
  apply measure_ne_top_of_subset _ (Shell.box_ne Q
    (s := Q.s+4*w) (by linarith [Shell.room hw hs]))
  intro x hx
  have : -4*w < Q.depth x := hx
  rw [Shell.depth] at this
  exact Shell.in_box (by linarith)

lemma Plan.price_int (P : Plan θ Q e u w) (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s)
    (hu : u.IsState) (hg : Sea P.b G) :
    IntegrableOn ((P.assembly hu G).price P.ψ) (Q.inside w) volume := by
  let F := P.assembly hu G
  have h := P.ready hw hu hg
  have hk : Integrable F.kinetic volume := by
    have := pair_separable
    obtain ⟨v,hv,hv'⟩ := Frame.diagonalize h.toSobolev
    have hb : F.contractive := by
      intro f hf
      refine (P.allowance hw hu hg hf).trans (integral_mono
        (reserve_int P.lip.choose_spec.continuous P.range hf)
        (hf.integrable_norm_pow (p := 2) (by decide)) ?_)
      exact fun x => mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
    exact (hv' h hb).trial.kinetic_integral.1.congr hv.energy
  have hr := Frame.rho_int h.toSobolev
  have hv := inside_ne hw hs
  have hi : IntegrableOn ((F.occupied ∪ {x | P.ψ x ≠ 0}).indicator (fun _ => (1:ℝ)))
      (Q.inside w) volume :=
    (integrableOn_const hv).indicator₀ (by
      have hm : MeasurableSet {x | P.ψ x ≠ 0} :=
        (isClosed_eq P.lip.choose_spec.continuous continuous_const).isOpen_compl.measurableSet
      exact ((Frame.region_meas h.toSobolev).union hm.nullMeasurableSet).mono_ac
        Measure.restrict_le_self.absolutelyContinuous)
  obtain ⟨L,hl⟩ := P.lip
  have ha : IntegrableOn (fun x => ‖fderiv ℝ P.ψ x‖^2) (Q.inside w) volume :=
    (integrableOn_const (C := (L:ℝ)^2) hv).mono'
      ((measurable_fderiv ℝ P.ψ).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hl) 2)
  have hb : IntegrableOn (fun x => P.ψ x^2) (Q.inside w) volume :=
    (integrableOn_const (C := (1:ℝ)) hv).mono' (hl.continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (P.range x).1 (P.range x).2)
  exact ((hk.integrableOn.sub (hr.integrableOn.const_mul _)).add (ha.const_mul _)).add
    ((hi.sub hb).const_mul _)

end RoundDrop.Splice
