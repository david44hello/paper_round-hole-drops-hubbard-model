-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Momentum

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
variable {d : Dim} {j : ℕ} {F : Tuple d j}

theorem channel_integral (hf : Competitor (whole d) F) (i : Fin j)
    {g b : Space d → ℝ} (hg : Continuous g) (hsq : ∀ x, g x ^ 2 = b x)
    (hi : Integrable (fun ξ => b ξ * ‖𝓕 (F.value i) ξ‖ ^ 2) volume) :
    Integrable (fun x => (pureState F).frequencyDensity g i.val x) volume ∧
    (∫ x, (pureState F).frequencyDensity g i.val x) = ∫ ξ, b ξ * ‖𝓕 (F.value i) ξ‖ ^ 2 := by
  let V : Wave d := 𝓕 ((tupleL2 hf i).toLp _)
  have hw : (pureState F).weighted g i.val = (fun ξ => g ξ • V ξ) := by
    funext ξ
    unfold Orbitals.weighted
    have hm : MemLp ((pureState F).G i.val) 2 volume := by rw [pure_value]; exact tupleL2 hf i
    rw [dite_eq_left hm]
    have hl : hm.toLp _ = (tupleL2 hf i).toLp _ := by
      apply Lp.ext
      exact hm.coeFn_toLp.trans ((Filter.EventuallyEq.of_eq (pure_value F i)).trans (tupleL2 hf i).coeFn_toLp.symm)
    rw [hl]
  have he : (V : Space d → Spinor) =ᵐ[volume] 𝓕 (F.value i) :=
    Plancherel.forward_ae (tupleL1 hf i) (tupleL2 hf i)
  have hh : (fun ξ => ‖(pureState F).weighted g i.val ξ‖^2) =ᵐ[volume]
      (fun ξ => b ξ * ‖𝓕 (F.value i) ξ‖^2) := by
    filter_upwards [he] with ξ hξ
    simp only [hw,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hsq,hξ]
  have hwp : MemLp ((pureState F).weighted g i.val) 2 volume := by
    have ha : AEStronglyMeasurable ((pureState F).weighted g i.val) volume := by
      rw [hw]
      exact hg.aestronglyMeasurable.smul (Lp.aestronglyMeasurable V)
    exact (memLp_two_iff_integrable_sq_norm ha).mpr (hi.congr hh.symm)
  let w : Wave d := hwp.toLp _
  have hw' : ‖𝓕⁻ w‖ = ‖w‖ := by
    rw [← Lp.norm_fourier_eq (𝓕⁻ w), FourierTransform.fourier_fourierInv_eq]
  simp only [Orbitals.frequencyDensity, dite_eq_left hwp]
  refine ⟨(Lp.memLp (𝓕⁻ w)).integrable_norm_pow (p := 2) (by decide), ?_⟩
  exact (wave_norm (v := 𝓕⁻ w) (f := fun x => (𝓕⁻ w : Wave d) x) (by rfl)).symm.trans
    ((congrArg (· ^ 2) hw').trans ((wave_norm hwp.coeFn_toLp).trans (integral_congr_ae hh)))

theorem thermal_lower (hf : Competitor (whole d) F) (hh : FiniteHeat F) :
    Integrable (pureState F).D₁ volume ∧
    (∑ i, hotEnergy (F.value i)) ≤ ∫ x, (pureState F).D₁ x := by
  have hp : Continuous (high (d := d)) := by unfold high OptimalBalls.kin; fun_prop
  have hm : Continuous (low (d := d)) := by unfold low OptimalBalls.kin; fun_prop
  have hb (ξ : Space d) : high ξ ^ 2 = max (OptimalBalls.kin ξ - kappaConst d) 0 :=
    Real.sq_sqrt (le_max_right _ _)
  have hc (ξ : Space d) : low ξ ^ 2 = lowWeight d ξ := Real.sq_sqrt (le_max_right _ _)
  obtain ⟨hi, hs⟩ := low_control hf
  have h1 (i : Fin j) := channel_integral hf i hp hb (hh i)
  have h2 (i : Fin j) := channel_integral hf i hm hc (hi i)
  have h3 := Kernel.seaTerm_spec (Ω := phase F) (show volume (phase F) ≠ ⊤ from hf.2.1) (kappaConst d)
  have hi1 := integrable_finsetSum Finset.univ (fun i _ => (h1 i).1)
  have hi2 := integrable_finsetSum Finset.univ (fun i _ => (h2 i).1)
  have eq : (pureState F).D₁ = fun x =>
      (∑ i : Fin j, (pureState F).frequencyDensity high i.val x) +
      ((∫ y in phase F, ‖lowKernel (x-y)‖ ^ 2) -
        ∑ i : Fin j, (pureState F).frequencyDensity low i.val x) := by
    funext x
    simp only [Orbitals.D₁,pure_region,pure_sum]
  rw [eq]
  refine ⟨hi1.add (h3.1.sub hi2), ?_⟩
  have hk : Integrable (fun x : Space d => ∫ y in phase F, ‖lowKernel (x-y)‖ ^ 2) volume := h3.1
  have hk' : (∫ x : Space d, ∫ y in phase F, ‖lowKernel (x-y)‖ ^ 2) =
      OptimalBalls.seaEnergy d.toNat (kappaConst d) * volume.real (phase F) := h3.2
  rw [integral_add hi1 (g := fun x => (∫ y in phase F, ‖lowKernel (x-y)‖ ^ 2) -
      ∑ i : Fin j, (pureState F).frequencyDensity low i.val x) (hk.sub hi2),
    integral_sub hk hi2, hk', integral_finsetSum _ (fun i _ => (h1 i).1),
    integral_finsetSum _ (fun i _ => (h2 i).1)]
  apply le_add_of_le_of_nonneg
  · exact le_of_eq (Finset.sum_congr rfl fun i _ => (h1 i).2.symm)
  · exact sub_nonneg.mpr ((Finset.sum_congr rfl fun i _ => (h2 i).2).trans_le hs)

end RoundDrop
