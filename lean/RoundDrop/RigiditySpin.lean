-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityDense

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals
open SpinFrame

variable {d : Dim} {u : Orbitals d} {p : Direction}

abbrev spin (p : Direction) := baseSpinor p

lemma spin_unit (hp : ‖p‖ = 1) : ‖spin p‖ = 1 := baseSpinor_norm hp

lemma spin_neg (hp : ‖p‖ = 1) : ‖-p‖ = 1 := by rwa [norm_neg]

lemma pauli_sum (p : Direction) (v : Spinor) :
    pauliProject p v + pauliProject (-p) v = v := by
  ext i
  fin_cases i <;> simp [HubbardRegion.Pieces.pauliProject_zero,
    HubbardRegion.Pieces.pauliProject_one] <;> ring

lemma spin_parts (hp : ‖p‖ = 1) (v : Spinor) :
    ‖⟪spin p,v⟫_ℂ‖^2 + ‖⟪spin (-p),v⟫_ℂ‖^2 = ‖v‖^2 := by
  have he := HubbardRegion.Pieces.pauli_contract p hp v
  rw [show v - pauliProject p v = pauliProject (-p) v from
    sub_eq_iff_eq_add'.mpr (pauli_sum p v).symm,
    baseSpinor_pauliProject hp,baseSpinor_pauliProject (spin_neg hp),norm_smul,norm_smul,
    spin_unit hp,spin_unit (spin_neg hp),mul_one,mul_one] at he
  exact he

lemma anti_fix (hp : ‖p‖ = 1) : pauliProject p (spin (-p)) = 0 := by
  have he := pauli_sum p (spin (-p))
  rw [baseSpinor_fix (spin_neg hp)] at he
  exact add_right_cancel (he.trans (zero_add _).symm)

lemma projected_bound (h : u.IsState) (v : Wave d) :
    u.gammaForm v ≤ ∫ y, ‖u.P y (v y)‖^2 := by
  have hm := h.projected (Lp.memLp v)
  let w := hm.toLp _
  have he : analyze h v = analyze h w := by
    apply lp.ext
    funext i
    rw [analyze_apply,analyze_apply]
    rcases (h.weights i).1.eq_or_lt with hi|hi
    · simp [← hi]
    rw [orb_pair,orb_pair]
    congr 1
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp,h.aligned i hi] with y hy hx
    change ⟪u.G i y,v y⟫_ℂ = ⟪u.G i y,hm.toLp _ y⟫_ℂ
    rw [hy]
    by_cases ho : y ∈ u.occupied
    · rw [P,ite_eq_left ho,pauliProject_self_adjoint]
      rw [P,ite_eq_left ho] at hx
      rw [hx]
    rw [P,ite_eq_right ho] at hx
    simp [← hx]
  rw [← analyze_sq h, he, ← wave_norm hm.coeFn_toLp]
  exact pow_le_pow_left₀ (norm_nonneg _) (analyze_bound h w) 2

lemma backward_low (x : Space d) (z : Spinor) :
    ⇑(𝓕⁻ (row z x (L d)) : Wave d) =ᵐ[volume]
      fun y => conj (lowKernel (x-y)) • z := by
  let g := fun ξ : Space d => (tone x ξ * (low ξ : ℂ)) • z
  have he : ⇑(row z x (L d)) =ᵐ[volume] g := by
    filter_upwards [row_ae z x (L d),low_ae d] with ξ hx hl
    rw [hx,hl]
  have hm : MemLp g 2 volume := (Lp.memLp _).ae_eq he
  have hi : Integrable g volume := by
    refine ((low_l1 d).norm.mul_const ‖z‖).mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => by simp only [g,norm_smul,norm_mul,tone_norm,one_mul,le_refl]
  rw [show row z x (L d) = hm.toLp g from Lp.ext (he.trans hm.coeFn_toLp.symm)]
  refine (Plancherel.inverse_ae hi hm).trans (Eventually.of_forall fun y => ?_)
  change 𝓕⁻ g y = conj (lowKernel (x-y)) • z
  rw [lowKernel,Real.fourierInv_eq', Real.fourierInv_eq',← integral_conj,← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [g,tone,smul_eq_mul,map_mul,Complex.conj_ofReal,← Complex.exp_conj,
    Complex.conj_I,smul_smul,real_inner_comm ξ x,inner_sub_right,← mul_assoc,← Complex.exp_add]
  congr 3
  push_cast
  ring

lemma response_low (h : u.IsState) (x : Space d) (z : Spinor) (i : ℕ) :
    ‖response h (row z x (L d)) i‖^2 =
      u.ν i * ‖⟪z,∫ y, lowKernel (x-y) • u.G i y⟫_ℂ‖^2 := by
  change ‖observe h (𝓕⁻ (row z x (L d))) i‖^2 = _
  rw [observe_sq,norm_inner_symm,L2.inner_def]
  have hi : Integrable (fun y => lowKernel (x-y) • u.G i y) volume :=
    memLp_one_iff_integrable.mp ((low_kernel_test x).1.smul
      (show MemLp (u.G i) 2 volume from (h.h1 i).1))
  rw [← integral_inner hi]
  congr 3
  apply integral_congr_ae
  filter_upwards [backward_low x z,(show MemLp (u.G i) 2 volume from (h.h1 i).1).coeFn_toLp]
    with y hy hg
  simp only [orb,hg,hy,inner_smul_left,inner_smul_right,starRingEnd_self_apply]

lemma response_pay (h : u.IsState) (hp : ‖p‖ = 1) :
    ∀ᵐ x ∂volume, ‖response h (row (spin p) x (L d))‖^2 +
      ‖response h (row (spin (-p)) x (L d))‖^2 =
        ∑' i, u.ν i * u.frequencyDensity low i x := by
  have ha (i) : ∀ᵐ x ∂volume, u.ν i * u.frequencyDensity low i x =
      u.ν i * ‖∫ y, lowKernel (x-y) • u.G i y‖^2 := by
    rcases (h.weights i).1.eq_or_lt with hi|hi
    · simp [← hi]
    exact (h.low_spatial hi).mono fun x hx => by rw [hx]
  have summ (v : Coeff) : Summable (fun i => ‖v i‖^2) := by
    simpa using (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  rw [coeff_sq,coeff_sq,← (summ _).tsum_add (summ _)]
  exact tsum_congr fun i => by rw [response_low,response_low,← mul_add,spin_parts hp,hx]

end Rigidity
end RoundDrop
