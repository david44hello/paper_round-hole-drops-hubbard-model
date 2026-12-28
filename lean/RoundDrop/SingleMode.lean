-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Cross

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
open OptimalBalls (kin)
open Orbitals
namespace LocalizationProof

variable {d : Dim} {u : Orbitals d} {f g : Space d → ℝ} {i : ℕ}

def difference (q ξ : Space d) := (diff low q ξ - diff high q ξ) / 2

lemma difference_bound (q ξ : Space d) : |difference q ξ| ≤ symbol q ξ := by
  have hh : 0 ≤ diff high q ξ := sq_nonneg _
  have hl : 0 ≤ diff low q ξ := sq_nonneg _
  unfold difference symbol
  rw [abs_le]
  constructor <;> linarith

lemma channel_eq (ξ : Space d) : high ξ^2 - low ξ^2 = kin ξ - kappaConst d := by
  rw [high,low,Real.sq_sqrt (le_max_right _ _),Real.sq_sqrt (le_max_right _ _)]
  rcases le_total (kin ξ) (kappaConst d) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]

lemma difference_eq (q ξ : Space d) :
    high (ξ+q) * high ξ - low (ξ+q) * low ξ + kappaConst d - (kin (ξ+q)+kin ξ)/2 =
      difference q ξ := by
  unfold difference diff
  linarith only [channel_eq ξ,channel_eq (ξ+q)]

lemma transform_low_high (h : u.IsState) (hi : 0 < u.ν i)
    (hm : MemLp (u.weighted g i) 2 volume) :
    Transforms (fun x => (𝓕⁻ (hm.toLp _) : Wave d) x) (fun ξ => g ξ • 𝓕 (u.G i) ξ) := by
  let w : Wave d := 𝓕⁻ (hm.toLp _)
  have he : (Lp.memLp w).toLp _ = w := by exact Lp.ext (Lp.memLp w).coeFn_toLp
  refine ⟨Lp.memLp w,?_⟩
  rw [he,show 𝓕 w = (hm.toLp _ : Wave d) from FourierTransform.fourier_fourierInv_eq _]
  have hv : MemLp (u.G i) 2 volume := (h.h1 i).1
  filter_upwards [hm.coeFn_toLp, Plancherel.forward_ae (h.orbital_l1 hi) hv] with ξ hx hξ
  rw [hx,u.weighted_eq h,hξ]

lemma band_match (hf : SmoothTest f) (h : u.IsState) (hi : 0 < u.ν i)
    (hm : MemLp (u.weighted g i) 2 volume) :
    Match f (fun x => ((f x * u.frequencyDensity g i x : ℝ) : ℂ))
      (fun q ξ => (↑(g (ξ+q) * g ξ : ℝ) : ℂ) * ⟪𝓕 (u.G i) (ξ+q),𝓕 (u.G i) ξ⟫_ℂ) := by
  simp only [frequencyDensity,dite_eq_left hm]
  exact square_match hf (transform_low_high h hi hm)

def modeCost (u : Orbitals d) (i : ℕ) (f : Space d → ℝ) (x : Space d) :=
  f x * u.frequencyDensity high i x - f x * u.frequencyDensity low i x +
    kappaConst d * (f x * ‖u.G i x‖^2) - jet (u.G i) (u.grad i) f x

def overlap (u : Orbitals d) (i : ℕ) (q ξ : Space d) :=
  ⟪𝓕 (u.G i) (ξ+q),𝓕 (u.G i) ξ⟫_ℂ

lemma mode_match (hf : SmoothTest f) (h : u.IsState) (hi : 0 < u.ν i) :
    Match f (fun x => (u.ν i : ℂ) * (modeCost u i f x : ℂ))
      (fun q ξ => (u.ν i : ℂ) * ((difference q ξ : ℂ) * overlap u i q ξ)) := by
  have hv : MemLp (u.G i) 2 volume := (h.h1 i).1
  have ht : Transforms (u.G i) (𝓕 (u.G i)) :=
    ⟨hv, Plancherel.forward_ae (h.orbital_l1 hi) hv⟩
  have hg (a : Fin d.toNat) : Transforms (u.grad i a) (fun ξ => coeff ξ a • 𝓕 (u.G i) ξ) :=
    ⟨((h.h1 i).2 a).1,WeakFourier.fourier_toLp_grad_of_integrable (h.h1 i) (h.orbital_l1 hi) a⟩
  have h1 := band_match hf h hi (h.weighted_mem (g := high)
    (by unfold high kin; fun_prop) i (h.high_bound i).2.2.2)
  have h2 := band_match hf h hi (h.weighted_mem (g := low)
    (by unfold low kin; fun_prop) i (h.low_bound i).2.2.2)
  have he := (((h1.sub h2).add ((pairing_match hf ht ht).mul (kappaConst d))).sub
    (jet_match hf ht hg)).mul (u.ν i)
  refine he.congr (fun x => ?_) (fun q ξ => ?_)
  · simp [modeCost,inner_self_eq_norm_sq_to_K]
  rw [← difference_eq]
  unfold overlap
  push_cast
  ring

end LocalizationProof

end RoundDrop
