-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesFrequency
public import RoundDrop.SpliceProduct

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open Faces.Packets SpinFrame
variable {b : Space d → Spinor} {L : NNReal}

abbrev AxisSpin := Fin (Module.finrank ℝ Spinor)
def basis := stdOrthonormalBasis ℝ Spinor

def part (b : Space d → Spinor) (i : AxisSpin) (x : Space d) := ⟪basis i,b x⟫_ℝ

lemma part_lip (hl : LipschitzWith L b) (i : AxisSpin) :
    ∃ K, LipschitzWith K (part b i) :=
  ⟨_,(innerSL ℝ (basis i)).lipschitzWith.comp hl⟩

lemma part_compact (hc : HasCompactSupport b) (i : AxisSpin) :
    HasCompactSupport (part b i) :=
  hc.comp_left (g := fun w => ⟪basis i,w⟫_ℝ) (inner_zero_right _)

def wave (b : Space d → Spinor) (x ξ : Space d) := seaWave b (frequency ξ) x

def speed (b : Space d → Spinor) (a : Fin d.toNat) (x ξ : Space d) :=
  ∑ i, slope (part b i) (basis i) a x ξ

lemma wave_split (b : Space d → Spinor) (x ξ : Space d) :
    wave b x ξ = ∑ i, mode (part b i) (basis i) x ξ := by
  simp only [wave,seaWave,mode,plane,part,mul_comm Complex.I]
  conv_lhs => rw [← basis.sum_repr (b x)]
  simp only [OrthonormalBasis.repr_apply_apply, Finset.smul_sum]
  simp_rw [smul_comm (Complex.exp _)]

lemma speed_ae (hl : LipschitzWith L b) :
    ∀ᵐ x ∂volume, ∀ ξ a, speed b a x ξ = fderiv ℝ (seaWave b (frequency ξ)) x (axis a) := by
  have hd : ∀ᵐ x ∂volume, ∀ i, DifferentiableAt ℝ (part b i) x :=
    ae_all_iff.mpr fun i => (part_lip hl i).choose_spec.ae_differentiableAt
  filter_upwards [hd] with x hx ξ a
  let F (i : AxisSpin) (y : Space d) := mode (part b i) (basis i) y ξ
  have hs (i : AxisSpin) := (plane_smooth (basis i) (frequency ξ)).differentiable (by simp) x
  have hf (i) : DifferentiableAt ℝ (F i) x := (hx i).smul (hs i)
  have he : seaWave b (frequency ξ) = fun y => ∑ i, F i y :=
    funext fun y => wave_split b y ξ
  rw [he,fderiv_fun_sum (fun i _ => hf i),sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slope_rule]
  unfold F mode
  rw [fderiv_fun_smul (hx i) (hs i),add_comm]
  rfl

theorem wave_family (hl : LipschitzWith L b) (hc : HasCompactSupport b) :
    Faces.Packets.Family (frequencies d) (wave b) (speed b) := by
  have h (i : AxisSpin) :=
    sea_family (part_lip hl i).choose_spec (part_compact hc i) (basis.orthonormal.norm_eq_one i)
  constructor
  · have he : Function.uncurry (wave b) =
        fun z => ∑ i, Function.uncurry (mode (part b i) (basis i)) z :=
      funext fun z => wave_split b z.1 z.2
    unfold SquareField
    rw [he]
    exact memLp_finsetSum Finset.univ (fun i _ => (h i).val)
  · intro a
    change MemLp (fun z : Space d × Space d =>
      ∑ i, Function.uncurry (slope (part b i) (basis i) a) z) 2 (volume.prod (frequencies d))
    exact memLp_finsetSum Finset.univ (fun i _ => (h i).grad a)
  intro a
  filter_upwards [ae_all_iff.mpr fun i => (h i).weak a] with ξ hξ
  simp only [wave_split,speed]
  exact weak_sum hξ

lemma integral_frequencies (f : Space d → ℝ) :
    (∫ ξ, f (frequency ξ) ∂frequencies d) =
      ∫ p in fermiBall d (kappaConst d), f p ∂(HubbardPlane.momMeasure d.toNat) := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [frequencies,← integral_indicator (band_measurable d _),
    ← integral_indicator (measurableSet_fermiBall d _)]
  have he : (band d (kappaConst d)).indicator (fun ξ => f (frequency ξ)) =
      fun ξ => (fermiBall d (kappaConst d)).indicator f ((2 * Real.pi) • ξ) := by
    funext ξ
    have hm : ξ ∈ band d (kappaConst d) ↔
        (2*Real.pi) • ξ ∈ fermiBall d (kappaConst d) := by
      change (2 * Real.pi * ‖ξ‖)^2 < _ ↔ ‖(2*Real.pi) • ξ‖^2 < _
      rw [norm_smul,Real.norm_of_nonneg hp.le]
    by_cases h : ξ ∈ band d (kappaConst d)
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hm.mp h)]
      rfl
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt hm.mpr h)]
  rw [he,Contact.scale_integral hp,HubbardPlane.momMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

end RoundDrop.Splice
