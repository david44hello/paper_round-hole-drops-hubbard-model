-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupTest
public import RoundDrop.BlowupLimit

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

variable {Q : Window d} {θ : RoundDrop.Cutoff} {j : ℕ} {F : Tuple d j}
  {b : Space d} {δ w : ℝ} {ν : Measure (Space d)} {K : NNReal}

def squared (θ : RoundDrop.Cutoff) (Q : Window d) (j : ℕ) (b : Space d)
    (w : ℝ) (z : Space d × ℝ) (x : Space d) :=
  (resize (moved Q j b z.1) z.2).cut θ w x ^ 2

def meanCut (θ : RoundDrop.Cutoff) (Q : Window d) (j : ℕ) (b : Space d)
    (δ w : ℝ) (ν : Measure (Space d)) (x : Space d) :=
  ∫ z, squared θ Q j b w z x ∂ν.prod (volume.restrict (radii Q.s δ (stretch d j)))

lemma squared_continuous (θ : RoundDrop.Cutoff) (Q : Window d) (j : ℕ) (b : Space d) (w : ℝ) :
    Continuous (Function.uncurry (squared θ Q j b w)) := by
  let P : Window d := ⟨0,Q.U,0⟩
  have he (y x : Space d) :
      rad (moved Q j b y) x = rad P (x - (stretch d j • (Q.z + y) + b)) := by
    simp [rad, moved, P, Window.coord]
  have hc : Continuous (fun z : (Space d × ℝ) × Space d =>
      rad P (z.2 - (stretch d j • (Q.z + z.1.1) + b))) :=
    (rad_lip P).continuous.comp (by fun_prop)
  change Continuous (fun z : (Space d × ℝ) × Space d =>
    θ.θ ((z.1.2 - rad (moved Q j b z.1.1) z.2) / w) ^ 2)
  simp_rw [he]
  exact (θ.smooth.continuous.comp ((continuous_fst.snd.sub hc).div_const w)).pow 2

lemma squared_bound (z : Space d × ℝ) (x : Space d) :
    ‖squared θ Q j b w z x‖ ≤ 1 := by
  unfold squared Window.cut
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (θ.range _).1 (θ.range _).2

lemma squared_lip (hK : LipschitzWith K θ.θ) (hw : 0 < w) (z : Space d × ℝ) :
    LipschitzWith (2*(K / ⟨w,hw.le⟩)) (squared θ Q j b w z) := by
  let T := resize (moved Q j b z.1) z.2
  let φ := T.cut θ w
  have hφ (x) : φ x ∈ Set.Icc (0:ℝ) 1 := θ.range _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (φ x ^ 2) (φ y ^ 2) ≤ _
  let L : NNReal := K / ⟨w,hw.le⟩
  have hd : |φ x - φ y| ≤ (L:ℝ) * dist x y := by
    rw [← Real.dist_eq]
    exact (cut_lip T hK hw).dist_le_mul x y
  rw [Real.dist_eq, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hφ x).1 (hφ y).1),
    NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  exact mul_le_mul (by linarith [(hφ x).2,(hφ y).2]) hd (abs_nonneg _) (by norm_num)

/-- Averaging in the centers is needed only in the analytic comparison.
Choose a single shift before using the uniform bound on its band costs. -/
theorem pick_shift [IsProbabilityMeasure ν] (hs : ∀ᵐ y ∂ν, SmallShift Q δ y)
    (hK : LipschitzWith K θ.θ) (hw : 0 < w)
    (hj : 1 ≤ j) (hf : Minimizes (whole d) F) (b : Space d) :
    ∃ y, SmallShift Q δ y ∧
      let h := sampled (pureState F) θ (moved Q j b y) w
      let J := radii Q.s δ (stretch d j)
      IntegrableOn h J volume ∧ (∫ t in J, h t) ≤
        (pureState F).localEnergy (meanCut θ Q j b δ w ν) + (4*d.toNat*(K:ℝ)^2/w)*j := by
  let J := radii Q.s δ (stretch d j)
  let ρ := (volume : Measure ℝ).restrict J
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr
    (by unfold J radii; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let h (z : Space d × ℝ) := (pureState F).localEnergy (squared θ Q j b w z)
  have ha := action_average (μ := ν.prod ρ) hf.1 (squared_continuous θ Q j b w)
    squared_bound (squared_lip hK hw)
  have hi : Integrable h (ν.prod ρ) := ha.1
  have hm : ∀ᵐ y ∂ν, SmallShift Q δ y ∧ Integrable (fun t => h (y,t)) ρ :=
    hs.and hi.prod_right_ae
  obtain ⟨y,hy,hcost⟩ := exists_notMem_null_le_integral hi.integral_prod_left (ae_iff.mp hm)
  have hy' : SmallShift Q δ y ∧ Integrable (fun t => h (y,t)) ρ := not_not.mp hy
  let P := moved Q j b y
  have he : sampled (pureState F) θ P w = fun t => h (y,t) + price F P θ w t := by
    funext t
    exact cutoff_identity hj hf (cut_lip (resize P t) hK hw) (fun x => θ.range _)
  have hp : Integrable (price F P θ w) ρ := price_int hf.1 P hK hw _ _
  have hu : (∫ t, h (y,t) ∂ρ) ≤ (pureState F).localEnergy (meanCut θ Q j b δ w ν) :=
    hcost.trans_eq ((integral_prod h hi).symm.trans ha.2)
  refine ⟨y,hy'.1,?_⟩
  change Integrable (sampled (pureState F) θ P w) ρ ∧
    (∫ t, sampled (pureState F) θ P w t ∂ρ) ≤ _
  rw [he, integral_add hy'.2 hp]
  exact ⟨hy'.2.add hp, add_le_add hu (price_average hf.1 P hK hw _ _)⟩

end RoundDrop.Blowup
