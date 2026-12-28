-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.StateBessel
import all RoundDrop.SeaTerm

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
variable {d : Dim}

/-- Multiplying the low symbol by a character translates the kernel. -/
lemma low_kernel_test (x : Space d) :
    MemLp (fun y => lowKernel (x-y)) 2 volume ∧
      ∀ v : Space d → Spinor, Integrable v volume →
        𝓕⁻ (fun ξ => low ξ • 𝓕 v ξ) x = ∫ y, lowKernel (x-y) • v y := by
  let e (ξ : Space d) := Complex.exp ((↑(2 * Real.pi * ⟪ξ,x⟫_ℝ) : ℂ) * Complex.I)
  let b (ξ : Space d) := e ξ * (low ξ : ℂ)
  have hc : Continuous b := by unfold b e low OptimalBalls.kin; fun_prop
  have hb : HasCompactSupport b := ((Kernel.hasCompactSupport_gMinus
    (d := d.toNat) (kappaConst d)).comp_left Complex.ofReal_zero).mul_left
  have ha : (fun y => lowKernel (x-y)) = 𝓕 b := by
    funext y
    rw [lowKernel,Real.fourierInv_eq',Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [b,e,smul_eq_mul,inner_sub_right,← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hi : Integrable b volume := hc.integrable_of_hasCompactSupport hb
  have hm : MemLp b 2 volume := hc.memLp_of_hasCompactSupport (p := 2) hb
  refine ⟨ha.symm ▸ (OptimalBalls.plancherel hi hm).1,fun v hv => ?_⟩
  have eq := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
    Real.continuous_fourierChar continuous_inner hi hv
  rw [flip_innerₗ] at eq
  change (∫ ξ, 𝓕 b ξ • v ξ) = ∫ ξ, b ξ • 𝓕 v ξ at eq
  rw [← ha] at eq
  rw [eq,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [b,e,mul_smul,RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal]

namespace Orbitals
variable {u : Orbitals d}

lemma IsState.weighted_mem (h : u.IsState) {g : Space d → ℝ} (hg : Continuous g)
    (i : ℕ) (hi : Integrable (channel h g i) volume) : MemLp (u.weighted g i) 2 volume := by
  have hw : u.weighted g i = (fun ξ => g ξ • hat h i ξ) := funext fun ξ => u.weighted_eq h g i ξ
  rw [hw]
  refine (memLp_two_iff_integrable_sq_norm (hg.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable (hat h i)))).mpr ?_
  refine hi.congr (Eventually.of_forall fun ξ => ?_)
  change g ξ ^ 2 * ‖hat h i ξ‖ ^ 2 = ‖g ξ • hat h i ξ‖ ^ 2
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

lemma IsState.low_spatial (h : u.IsState) {i : ℕ} (hi : 0 < u.ν i) :
    ∀ᵐ x ∂volume, u.frequencyDensity low i x = ‖∫ y, lowKernel (x-y) • u.G i y‖^2 := by
  have hm := h.weighted_mem (g := low) (by unfold low OptimalBalls.kin; fun_prop) i
    (h.low_bound i).2.2.2
  have hl : MemLp (low (d := d)) 2 volume :=
    (Kernel.continuous_gMinus _).memLp_of_hasCompactSupport (Kernel.hasCompactSupport_gMinus _)
  have hw : u.weighted low i = (fun ξ => low ξ • hat h i ξ) := funext fun ξ => u.weighted_eq h low i ξ
  have hw1 : Integrable (u.weighted low i) volume := by
    rw [hw]
    exact memLp_one_iff_integrable.mp (hl.smul (r := 1) (Lp.memLp (hat h i)))
  have hv : MemLp (u.G i) 2 volume := (h.h1 i).1
  have hx := h.orbital_l1 hi
  have he : (hat h i : Space d → Spinor) =ᵐ[volume] 𝓕 (u.G i) := Plancherel.forward_ae hx hv
  filter_upwards [Plancherel.inverse_ae hw1 hm] with x hix
  rw [frequencyDensity,dite_eq_left hm,hix,← (low_kernel_test x).2 _ hx]
  congr 2
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [he] with ξ hξ
  simp only [hw,hξ]

theorem IsState.defect_positive (h : u.IsState) : ∀ᵐ x ∂volume, 0 ≤ u.D₁ x := by
  have ha (i : ℕ) : ∀ᵐ x ∂volume, u.ν i * u.frequencyDensity low i x =
      u.ν i * ‖∫ y, lowKernel (x-y) • u.G i y‖^2 := by
    rcases (h.weights i).1.eq_or_lt with hi|hi
    · simp [← hi]
    exact (h.low_spatial hi).mono fun x hx => by rw [hx]
  filter_upwards [ae_all_iff.mpr ha] with x hx
  unfold D₁
  refine add_nonneg (tsum_nonneg fun i => mul_nonneg (h.weights i).1
    (u.frequency_nonneg _ i x)) (sub_nonneg.mpr ?_)
  simp_rw [hx]
  exact h.scalar_test _ (low_kernel_test x).1

theorem IsState.defects_integrable (h : u.IsState) :
    Integrable u.defects volume ∧ (∀ᵐ x ∂volume, 0 ≤ u.defects x) := by
  refine ⟨(h.band_integral.1.add h.normal_integral.1).add h.translate_integrable,?_⟩
  filter_upwards [h.defect_positive] with x hx
  exact add_nonneg (add_nonneg hx (tsum_nonneg fun i => mul_nonneg (h.weights i).1
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (integral_nonneg fun z => sq_nonneg _)

end Orbitals

end RoundDrop
