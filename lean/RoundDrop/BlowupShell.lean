-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupCubes

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-- Radius measured with the axes of the window. -/
def rad (Q : Window d) (x : Space d) := ⨆ i, |Q.coord x i|

def resize (Q : Window d) (t : ℝ) : Window d := ⟨Q.z,Q.U,t⟩

lemma coord_le_rad (Q : Window d) (x : Space d) (i : Fin d.toNat) :
    |Q.coord x i| ≤ rad Q x :=
  le_ciSup (f := fun k => |Q.coord x k|) (Set.finite_range _).bddAbove i

lemma rad_sub (Q : Window d) (x y : Space d) : rad Q x - rad Q y ≤ dist x y := by
  have : Nonempty (Fin d.toNat) := ⟨firstAxis d⟩
  apply sub_le_iff_le_add.mpr
  apply ciSup_le
  intro i
  have hi : |Q.coord x i - Q.coord y i| ≤ dist x y := by
    have hh := PiLp.norm_apply_le (Q.coord x - Q.coord y) i
    rw [PiLp.sub_apply, Real.norm_eq_abs, Window.coord, Window.coord, ← map_sub,
      LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right, ← dist_eq_norm] at hh
    exact hh
  linarith [coord_le_rad Q y i, abs_sub_abs_le_abs_sub (Q.coord x i) (Q.coord y i)]

lemma rad_lip (Q : Window d) : LipschitzWith 1 (rad Q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  exact ⟨by linarith [rad_sub Q y x, dist_comm y x], rad_sub Q x y⟩

/-- Integrate g over the points seen at radius t. Each point is visible
for a length at most b-a, irrespective of the range of radii sampled. -/
def shell (Q : Window d) (a b : ℝ) (g : Space d → ℝ) (t : ℝ) :=
  ∫ x, (Set.Ioo (rad Q x + a) (rad Q x + b)).indicator (fun _ => g x) t

variable {Q : Window d} {a b l u w r t : ℝ} {g : Space d → ℝ}

lemma shell_average (Q : Window d) (l u : ℝ) (hab : a ≤ b)
    (hi : Integrable g volume) (hg : 0 ≤ᵐ[volume] g) :
    IntegrableOn (shell Q a b g) (Set.Ioo l u) volume ∧
    (∫ t in Set.Ioo l u, shell Q a b g t) ≤ (b-a) * ∫ x, g x := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioo l u)
  have : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let f (t : ℝ) (x : Space d) :=
    (Set.Ioo (rad Q x + a) (rad Q x + b)).indicator (fun _ => g x) t
  have hf : Integrable (Function.uncurry f) (ν.prod volume) := by
    let A := {z : ℝ × Space d | rad Q z.2 + a < z.1 ∧ z.1 < rad Q z.2 + b}
    have hm : MeasurableSet A := by
      have hc := (rad_lip Q).continuous
      exact (measurableSet_lt (by fun_prop) measurable_fst).inter
        (measurableSet_lt measurable_fst (by fun_prop))
    exact (hi.comp_snd ν).indicator hm
  refine ⟨hf.integral_prod_left, ?_⟩
  change (∫ t, ∫ x, f t x ∂volume ∂ν) ≤ _
  rw [integral_integral_swap hf, ← integral_const_mul]
  apply integral_mono_ae hf.integral_prod_right (hi.const_mul _)
  filter_upwards [hg] with x hx
  simp only [Function.uncurry, f]
  rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hx
  have he : volume.real (Set.Ioo (rad Q x + a) (rad Q x + b)) = b-a := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  refine le_trans ?_ he.le
  apply ENNReal.toReal_mono _ (Measure.restrict_le_self _)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

/-- Comparison with a shell only requires containment of the charged
points. This avoids assuming measurability of the radii-dependent costs. -/
lemma shell_majorant (Q : Window d) {E : Set (Space d)}
    (hi : Integrable g volume) (hg : 0 ≤ᵐ[volume] g)
    (h : ∀ x ∈ E, t ∈ Set.Ioo (rad Q x + a) (rad Q x + b)) :
    (∫ x in E, g x) ≤ shell Q a b g t := by
  let A := {x | t ∈ Set.Ioo (rad Q x + a) (rad Q x + b)}
  have hm : MeasurableSet A := by
    have hc := (rad_lip Q).continuous
    exact (measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_lt measurable_const (by fun_prop))
  have he : shell Q a b g t = ∫ x in A, g x := by
    rw [← integral_indicator hm]
    rfl
  rw [he]
  exact setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae hg)
    (show E ⊆ A from h).eventuallySubset

lemma band_meas (Q : Window d) (w : ℝ) : MeasurableSet (Q.band w) := by
  have hd : Continuous Q.depth := continuous_const.sub (rad_lip Q).continuous
  exact (measurableSet_lt measurable_const hd.measurable).inter
    (measurableSet_lt hd.measurable measurable_const)

lemma band_visible {x : Space d} (hx : x ∈ (resize Q t).band w) :
    t ∈ Set.Ioo (rad Q x + 0) (rad Q x + 4*w) := by
  change 0 < t - rad Q x ∧ t - rad Q x < 4*w at hx
  constructor <;> linarith [hx.1,hx.2]

lemma thick_visible {x : Space d} (hr : 0 < r)
    (hx : x ∈ cthickening r ((resize Q t).band w)) :
    t ∈ Set.Ioo (rad Q x + (-2*r)) (rad Q x + (4*w+2*r)) := by
  obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (by positivity : 0 < 2*r) (by linarith : r < 2*r) _ hx)
  obtain ⟨h₁,h₂⟩ := band_visible hy
  constructor <;> linarith [rad_sub Q x y,rad_sub Q y x,dist_comm x y]

lemma thick_fee (Q : Window d) (v : Orbitals d) (w t : ℝ)
    (hr : 0 < r) (hi : Integrable v.defects volume) (hg : 0 ≤ᵐ[volume] v.defects) :
    v.defect (cthickening r ((resize Q t).band w)) ≤
      shell Q (-2*r) (4*w+2*r) v.defects t :=
  shell_majorant Q hi hg fun _ hx => thick_visible hr hx

end RoundDrop.Blowup
