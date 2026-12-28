-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupIMS

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable {j : ℕ} {F : Tuple d j} {w : ℝ} {θ : RoundDrop.Cutoff} {K : NNReal}

lemma cutoff_lip (θ : RoundDrop.Cutoff) : ∃ K : NNReal, LipschitzWith K θ.θ := by
  obtain ⟨K,hK⟩ := θ.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (1 : ℝ) 2) isCompact_Icc
  let g (x : ℝ) := min (max x 1) 2
  have hg : LipschitzWith 1 g := (LipschitzWith.id.max_const 1).min_const 2
  have hr (x : ℝ) : g x ∈ Set.Icc (1:ℝ) 2 :=
    ⟨le_min (le_max_right _ _) one_le_two, min_le_right _ _⟩
  have he (x : ℝ) : θ.θ x = θ.θ (g x) := by
    rcases le_total x 1 with h|h
    · rw [θ.before _ h, θ.before _ ((min_le_left _ _).trans (max_le h le_rfl))]
    rcases le_total 2 x with h'|h'
    · rw [θ.after _ h', θ.after _ (le_min (h'.trans (le_max_left _ _)) le_rfl)]
    simp [g,max_eq_left h,min_eq_left h']
  refine ⟨K,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [he x,he y]
  apply (hK.dist_le_mul _ (hr x) _ (hr y)).trans
  exact mul_le_mul_of_nonneg_left (by simpa using hg.dist_le_mul x y) K.coe_nonneg

lemma cut_lip (P : Window d) (hK : LipschitzWith K θ.θ) (hw : 0 < w) :
    LipschitzWith (K / ⟨w,hw.le⟩) (P.cut θ w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (hK.dist_le_mul (P.depth x / w) (P.depth y / w)).trans
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hw]
  have hd : |P.depth x - P.depth y| ≤ dist x y := by
    change |P.s - rad P x - (P.s - rad P y)| ≤ dist x y
    rw [sub_sub_sub_cancel_left, ← Real.dist_eq, dist_comm (rad P y)]
    simpa using (rad_lip P).dist_le_mul x y
  change _ ≤ (K:ℝ)/w * dist x y
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd hw.le) K.coe_nonneg

lemma grad_off_band (P : Window d) (θ : RoundDrop.Cutoff) (hw : 0 < w)
    {x : Space d} (hx : x ∉ P.band w) : gradSq (P.cut θ w) x = 0 := by
  have hc : Continuous P.depth := continuous_const.sub (rad_lip P).continuous
  have he : ∃ c : ℝ, P.cut θ w =ᶠ[𝓝 x] fun _ => c := by
    rcases le_or_gt (P.depth x) 0 with h|h
    · refine ⟨0,?_⟩
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (h.trans_lt hw))] with y hy
      exact θ.before _ ((div_le_iff₀ hw).mpr (by rw [one_mul]; exact le_of_lt hy))
    have hh : 4*w ≤ P.depth x := le_of_not_gt fun hl => hx ⟨h,hl⟩
    refine ⟨1,?_⟩
    filter_upwards [hc.continuousAt.eventually
      (lt_mem_nhds (show 2*w < P.depth x by linarith))] with y hy
    exact θ.after _ ((le_div_iff₀ hw).mpr (le_of_lt hy))
  obtain ⟨c,h⟩ := he
  simp [gradSq, gradientSq, dAxis, h.fderiv_eq]

def price (F : Tuple d j) (P : Window d) (θ : RoundDrop.Cutoff) (w t : ℝ) :=
  ∫ x, gradSq ((resize P t).cut θ w) x * density F x

lemma price_le (hf : Competitor (whole d) F) (P : Window d)
    (hK : LipschitzWith K θ.θ) (hw : 0 < w) (t : ℝ) :
    price F P θ w t ≤ d.toNat * ((K:ℝ)/w)^2 * shell P 0 (4*w) (density F) t := by
  let T := resize P t
  have hg := grad_int hf (cut_lip T hK hw)
  have hn : 0 ≤ᵐ[volume] density F := ae_of_all _ (density_nonneg F)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (shell_majorant P (E := T.band w) (tuple_integrable hf) hn
      (fun _ hx => band_visible hx)) (by positivity))
  unfold price
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T.band w)
    (fun x hx => by rw [grad_off_band T θ hw hx, zero_mul]),
    ← integral_const_mul]
  apply integral_mono hg.integrableOn ((tuple_integrable hf).const_mul _).integrableOn
  exact fun x => mul_le_mul_of_nonneg_right (grad_bound (cut_lip T hK hw) x) (density_nonneg F x)

lemma price_int (hf : Competitor (whole d) F) (P : Window d)
    (hK : LipschitzWith K θ.θ) (hw : 0 < w) (l u : ℝ) :
    IntegrableOn (price F P θ w) (Set.Ioo l u) volume := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioo l u)
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let ψ (t : ℝ) := (resize P t).cut θ w
  have hc : Continuous (Function.uncurry ψ) := by
    have hm := (rad_lip P).continuous
    exact θ.smooth.continuous.comp
      ((continuous_fst.sub (hm.comp continuous_snd)).div_const w)
  have hg : Measurable (fun z : ℝ × Space d => gradSq (ψ z.1) z.2) := by
    unfold gradSq gradientSq dAxis
    exact Finset.measurable_fun_sum _ fun a _ =>
      (measurable_fderiv_apply_const_with_param ℝ hc (axis a)).pow_const 2
  have hi : Integrable (fun z : ℝ × Space d => gradSq (ψ z.1) z.2 * density F z.2)
      (ν.prod volume) := by
    apply ((tuple_integrable hf).comp_snd ν).bdd_mul hg.aestronglyMeasurable
      (c := d.toNat * ((K:ℝ)/w)^2)
    filter_upwards with z
    rw [Real.norm_of_nonneg (grad_nonneg _ _)]
    exact grad_bound (cut_lip _ hK hw) _
  exact hi.integral_prod_left

/-- The averaged price uses only the total mass j. No count of faces or
pointwise bound on the density enters this estimate. -/
theorem price_average (hf : Competitor (whole d) F) (P : Window d)
    (hK : LipschitzWith K θ.θ) (hw : 0 < w) (l u : ℝ) :
    (∫ t in Set.Ioo l u, price F P θ w t) ≤ (4*d.toNat*(K:ℝ)^2/w)*j := by
  have hn : 0 ≤ᵐ[volume] density F := ae_of_all _ (density_nonneg F)
  obtain ⟨hi,ha⟩ := shell_average P l u (by positivity : 0 ≤ 4*w) (tuple_integrable hf) hn
  have h := integral_mono (price_int hf P hK hw l u)
    (Integrable.const_mul hi _) (price_le hf P hK hw)
  rw [integral_const_mul] at h
  apply h.trans
  rw [mass_tuple hf, sub_zero] at ha
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by field_simp)

end RoundDrop.Blowup
