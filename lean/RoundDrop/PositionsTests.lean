-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsBasis
public import RoundDrop.PositionsContain

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Discrete

def cells (d : Dim) (l : Period) (s : Sample) (A : Finset (Sites d s)) : Set (Torus d l) :=
  {x | plocate d l s.L x ∈ A}

lemma cells_meas (A : Finset (Sites d s)) :
    MeasurableSet (cells d l s A) :=
  (mesh_periodic d l s.L).occupied_meas ⟨A,0,0⟩

/-- The continuum target of a finite lattice test, read on the chart
before the quotient by the period. -/
def reference (d : Dim) (l : Period) (j : ℕ) (s : Sample) (y : Space d)
    (A : Finset (Sites d s)) :=
  rhoStarConst d * volume.real (((periodic d l).cover ⁻¹' cells d l s A) ∩ dropBall d j y)

def traceOn {V : Type} {K : Kernel V} (F : Frame K j) (A : Finset V) :=
  ∑ i, ∑ x ∈ A, ‖F.f i x‖^2

lemma cell_integral (v : Sites d s → Spinor) (A : Finset (Sites d s)) :
    (∫ x in cells d l s A, ‖scaled d (Trial.rate l s) (plocate d l s.L) v x‖^2
      ∂(periodic d l).vol) = ∑ z ∈ A, ‖v z‖^2 := by
  classical
  let h := mesh_periodic d l s.L
  let g := fun z => if z ∈ A then ‖v z‖^2 else 0
  have hg : Off A g := fun z hz => by simp [g,hz]
  rw [← integral_indicator (cells_meas A)]
  refine Eq.trans ?_ ((h.scaled_integral hg).trans
    (Finset.sum_congr rfl fun z hz => by simp [g,hz]))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : plocate d l s.L x ∈ A
  · rw [Set.indicator_of_mem (show x ∈ cells d l s A from hx)]
    simpa [Trial.rate,g,hx,smul_eq_mul] using scaled_norm h v x
  rw [Set.indicator_of_notMem (show x ∉ cells d l s A from hx)]
  simp [g,hx]

lemma integral_bound {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (A : Set X) :
    |(∫ x in A, f x ∂μ) - ∫ x in A, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf.integrableOn hg.integrableOn,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral (hf.sub hg).abs (Eventually.of_forall fun _ => abs_nonneg _)

variable {G : HubbardRegion.Field d (Torus d l) j} {F : Tuple d j} {U : Set (Space d)}

/-- The full chart is used for the comparison. Values of the lift off the
chart vanish, even if the testing set has many periodic copies. -/
lemma Lift.test (h : Lift G F U) (A : Set (Torus d l)) (hA : MeasurableSet A) :
    (∫ x in A, density G x ∂(periodic d l).vol) =
      ∫ x in (periodic d l).cover ⁻¹' A, density F x := by
  have hp := h.chart.chart.2
  have hb : MeasurableSet ((periodic d l).cover ⁻¹' A) := hp.measurable hA
  rw [← integral_indicator hA,← integral_indicator hb]
  have hz : ∀ x ∉ U, ((periodic d l).cover ⁻¹' A).indicator (density F) x = 0 := by
    intro x hx
    simp [Set.indicator,density,(h.outside x hx).1]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  conv_lhs => rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable (by
    rw [hp.map_eq]
    exact ((Variation.density_integrable h.minimumT.1.1.1).indicator hA).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [h.copied] with x hx
  by_cases hmem : (periodic d l).cover x ∈ A
  · rw [Set.indicator_of_mem hmem,Set.indicator_of_mem
      (show x ∈ (periodic d l).cover ⁻¹' A from hmem),Size.copy_density hx]
  · rw [Set.indicator_of_notMem hmem,Set.indicator_of_notMem
      (show x ∉ (periodic d l).cover ⁻¹' A from hmem)]

lemma Lift.reference_bound (h : Lift G F U) (y : Space d) (s : Sample) (A : Finset (Sites d s)) :
    |(∫ x in cells d l s A, density G x ∂(periodic d l).vol) - reference d l j s y A| ≤
      discrepancy F (dropBall d j y) := by
  have hm : MeasurableSet (dropBall d j y) := Metric.isOpen_ball.measurableSet
  have hi : Integrable ((dropBall d j y).indicator (fun _ => rhoStarConst d)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const measure_ball_ne_top)
  have hf : Integrable (density F) volume := Variation.density_integrable h.minimum.1.1.1
  have hh := integral_bound hf hi ((periodic d l).cover ⁻¹' cells d l s A)
  rw [setIntegral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm] at hh
  rw [h.test _ (cells_meas A)]
  exact hh

/-- Strong convergence of the frame gives uniform convergence of traces
over every lattice subset, even one moving with the mesh. -/
lemma trace_uniform (p : Path d j l) {k : ℕ → ℕ}
    (B : ∀ n, p.Basis (k n)) (hg : Minimizes (periodic d l) G)
    (h : ∀ i, StrongL2 (periodic d l).vol (fun n => p.values (k n) (B n) i) (G.value i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Finset (Sites d (p.t (k n))),
      |traceOn (B n) A - ∫ x in cells d l (p.t (k n)) A, density G x ∂(periodic d l).vol| < ε := by
  let D := periodic d l
  let u := fun n i => p.values (k n) (B n) i
  have hu (n i) : MemLp (u n i) 2 D.vol :=
    scaled_mem (mesh_periodic d l (p.t (k n)).L) ((B n).family.off i)
  have hv (i) := (hg.1.1.1 i).1
  let err := fun n i => ∫ x, |‖u n i x‖^2 - ‖G.value i x‖^2| ∂D.vol
  have he (i) : Tendsto (fun n => err n i) atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (strong_square (fun n => hu n i) (hv i) (h i))
    rw [ENNReal.toReal_zero] at hh
    refine hh.congr fun n => ?_
    have hm : AEStronglyMeasurable (square (u n i) - square (G.value i)) D.vol :=
      (((hu n i).integrable_norm_pow (p := 2) (by decide)).sub
        ((hv i).integrable_norm_pow (p := 2) (by decide))).aestronglyMeasurable
    rw [Function.comp_apply,eLpNorm_one_eq_lintegral_enorm hm,← integral_norm_eq_lintegral_enorm hm]
    simp only [err,Pi.sub_apply,square,Real.norm_eq_abs]
  have ht := tendsto_finsetSum Finset.univ fun i _ => he i
  simp only [Finset.sum_const_zero] at ht
  filter_upwards [ht.eventually_lt_const hε] with n hn
  intro A
  have hi (i : Fin j) := (hv i).integrable_norm_pow (p := 2) (by decide)
  unfold density
  rw [traceOn,integral_finsetSum _ (fun i _ => (hi i).integrableOn),
    ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) hn
  rw [← cell_integral (d := d) (l := l) (s := p.t (k n))]
  exact integral_bound ((hu n i).integrable_norm_pow (p := 2) (by decide)) (hi i) _

end RoundDrop.Positions
