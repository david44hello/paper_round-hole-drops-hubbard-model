-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowSea

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
variable {d : Dim} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}

def phaseRate (q : Space d) (a : Fin d.toNat) : ℂ := (q a : ℂ) * Complex.I

def errorAt (q : Space d) (f : Space d → Spinor) (g : Fin d.toNat → Space d → Spinor)
    (s : Space d) := ∑ a, ‖g a s - phaseRate q a • f s‖^2

lemma error_int (hf : H1 (whole d) f g) (q : Space d) :
    Integrable (errorAt q f g) volume :=
  integrable_finsetSum _ fun a _ =>
    (((hf.2 a).1.sub (hf.1.const_smul (phaseRate q a))).integrable_norm_pow (p := 2) (by decide))

/-- Plancherel for the derivative after subtracting the modulation frequency. -/
lemma spread_eq (hf : H1 (whole d) f g) {R : ℝ} (hR : ∀ᵐ s ∂volume, R ≤ ‖s‖ → f s = 0)
    (q : Space d) :
    Integrable (spread q (hf.1.toLp f)) volume ∧
    (∫ ξ, spread q (hf.1.toLp f) ξ) = ∫ s, errorAt q f g s := by
  let X : Wave d := hf.1.toLp f
  let G (a : Fin d.toNat) : Wave d := (hf.2 a).1.toLp (g a)
  let Z (a) := G a - phaseRate q a • X
  have h₁ (a) : ⇑(Z a) =ᵐ[volume] fun s => g a s - phaseRate q a • f s :=
    wave_diff (v := G a) (w := phaseRate q a • X) (hf.2 a).1.coeFn_toLp
      ((Lp.coeFn_smul _ X).trans (by
        have he : ⇑X =ᵐ[volume] f := hf.1.coeFn_toLp
        filter_upwards [he] with s hs
        simp [hs]))
  have h₂ (a) : ∀ᵐ ξ ∂volume, (𝓕 (Z a) : Wave d) ξ =
      phaseRate (momentum ξ - q) a • (𝓕 X : Wave d) ξ := by
    have ht : 𝓕 (Z a) = 𝓕 (G a) - phaseRate q a • 𝓕 X := by
      change (Lp.fourierTransformₗᵢ (Space d) Spinor) (G a - phaseRate q a • X) = _
      rw [map_sub,map_smul]
      rfl
    have hb : ∀ᵐ ξ ∂volume, (𝓕 (G a) : Wave d) ξ =
        -((↑(-2 * Real.pi * ξ a : ℝ) * Complex.I : ℂ) • (𝓕 X : Wave d) ξ) :=
      symbol (a := a) hR (g := g a) (hf.2 a).2 hf.1 (hf.2 a).1
    rw [ht]
    filter_upwards [hb,Lp.coeFn_sub (𝓕 (G a)) (phaseRate q a • 𝓕 X),
      Lp.coeFn_smul (phaseRate q a) (𝓕 X)] with ξ h ha he
    rw [ha,Pi.sub_apply,h,he,Pi.smul_apply,← neg_smul,← sub_smul]
    congr 1
    simp [phaseRate,momentum,sub_mul]
  have h₃ : (fun ξ => ∑ a, ‖(𝓕 (Z a) : Wave d) ξ‖^2) =ᵐ[volume] spread q X := by
    filter_upwards [ae_all_iff.mpr h₂] with ξ h
    simp only [spread,EuclideanSpace.real_norm_sq_eq,Finset.sum_mul,h,norm_smul,mul_pow,
      phaseRate,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have ht (a) := (Lp.memLp (𝓕 (Z a))).integrable_norm_pow (p := 2) (by decide)
  refine ⟨(integrable_finsetSum _ fun a _ => ht a).congr h₃, ?_⟩
  rw [← integral_congr_ae h₃, integral_finsetSum _ fun a _ => ht a]
  have hi (a) : Integrable (fun s => ‖g a s - phaseRate q a • f s‖^2) volume :=
    ((hf.2 a).1.sub (hf.1.const_smul (phaseRate q a))).integrable_norm_pow (p := 2) (by decide)
  unfold errorAt
  rw [integral_finsetSum _ fun a _ => hi a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [wave_energy,Lp.norm_fourier_eq,wave_norm (h₁ a)]

def pol (p : Direction) : Spinor →L[ℂ] Spinor :=
  LinearMap.toContinuousLinearMap
    { toFun := pauliProject p
      map_add' := fun x y => by
        simp only [pauliProject, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' := fun c x => by
        simp only [pauliProject, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul,
          RingHom.id_apply] }

lemma pol_fourier (p : Direction) (hi : Integrable f volume) (ξ : Space d) :
    𝓕 (pol p ∘ f) ξ = pol p (𝓕 f ξ) := by
  have ht : Integrable (fun s => character ξ s • f s) volume :=
    hi.norm.mono' (((character_smooth ξ).continuous.aestronglyMeasurable).smul hi.aestronglyMeasurable)
      (Eventually.of_forall fun s => by simp [norm_smul, character,Complex.norm_exp])
  rw [Real.fourier_eq', Real.fourier_eq']
  change (∫ s, character ξ s • pol p (f s)) = pol p (∫ s, character ξ s • f s)
  rw [← (pol p).integral_comp_comm ht]
  simp only [map_smul]

/-- The total mass in the limiting spin line can be tested before the
Fourier transform. This makes the envelope condition spatial. -/
lemma spin_mass_eq (p : Direction) (hf : MemLp f 2 volume) (hi : Integrable f volume) :
    Integrable (spinMass p (hf.toLp f)) volume ∧
    (∫ ξ, spinMass p (hf.toLp f) ξ) = ∫ s, ‖pauliProject p (f s)‖^2 := by
  have h := (pol p).comp_memLp' hf
  have h₁ := Plancherel.forward_ae hi hf
  have hpi : Integrable (pol p ∘ f) volume := (pol p).integrable_comp hi
  have h₂ := Plancherel.forward_ae hpi h
  let Y : Wave d := h.toLp _
  have he : (fun ξ => ‖(𝓕 Y : Wave d) ξ‖^2) =ᵐ[volume] spinMass p (hf.toLp f) := by
    filter_upwards [h₁,h₂] with ξ hξ hξ'
    unfold spinMass Y
    rw [hξ,hξ',pol_fourier p hi]
    rfl
  refine ⟨((Lp.memLp (𝓕 Y)).integrable_norm_pow (p := 2) (by decide)).congr he,?_⟩
  rw [← integral_congr_ae he,wave_energy,Lp.norm_fourier_eq]
  exact wave_norm h.coeFn_toLp

end RoundDrop.SpectralWindow
