-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostEnergy
public import HubbardRegion.Discrete.Modulus
public import RoundDrop.WeakFourier

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open HubbardRegion.Discrete
open scoped FourierTransform
variable {f g : Space d → Spinor} {u : Orbitals d}

/-- The scalar factor for the translated difference of a plane wave. -/
def phaseSlope (p t : ℝ) := t⁻¹ • (Complex.exp (↑(t * p) * Complex.I) - 1)

lemma phaseSlope_le (p t : ℝ) (ht : t ≠ 0) : ‖phaseSlope p t‖ ≤ ‖p‖ := by
  rw [phaseSlope,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ht),
    mul_comm _ Complex.I,← norm_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma phaseSlope_limit (p : ℝ) :
    Tendsto (phaseSlope p) (𝓝[≠] 0) (𝓝 ((p:ℂ)*Complex.I)) := by
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (↑(t*p)*Complex.I))
      ((p:ℂ)*Complex.I) 0 := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).mul_const p)).mul_const Complex.I).cexp
    simpa [Function.comp_def] using h
  unfold phaseSlope
  simpa using hd.tendsto_slope_zero

lemma transform_sub (hf : Integrable f volume) (hg : Integrable g volume) (ξ : Space d) :
    𝓕 (f-g) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  rw [Real.fourier_eq,Real.fourier_eq,Real.fourier_eq,← integral_sub
    ((Real.fourierIntegral_convergent_iff ξ).mpr hf)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hg)]
  simp only [Pi.sub_apply,smul_sub]

lemma transform_delta (hf : Integrable f volume) (a : Fin d.toNat) (t : ℝ) (ξ : Space d) :
    𝓕 (delta (whole d) f t a) ξ = phaseSlope (2*Real.pi*ξ a) t • 𝓕 f ξ := by
  let h := fun x : Space d => f (x + t • axis a)
  have h' : 𝓕 h ξ = Complex.exp (↑(t * (2*Real.pi*ξ a)) * Complex.I) • 𝓕 f ξ := by
    have he : 𝓕 h ξ = Real.fourierChar (⟪t • axis a,ξ⟫_ℝ) • 𝓕 f ξ :=
      congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (innerₗ (Space d)) f (t • axis a)) ξ
    rw [he,Circle.smul_def,Real.fourierChar_apply,real_inner_smul_left,axis,
      EuclideanSpace.inner_single_left]
    simp only [conj_trivial,one_mul]
    rw [show 2 * Real.pi * (t * ξ a) = t * (2*Real.pi*ξ a) by ring]
  have hs : 𝓕 (delta (whole d) f t a) ξ = t⁻¹ • 𝓕 (h-f) ξ := by
    rw [Real.fourier_eq',Real.fourier_eq',← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    exact smul_comm _ (t⁻¹) (h x - f x)
  rw [hs,transform_sub (hf.comp_add_right _) hf,h',phaseSlope,smul_assoc,sub_smul,one_smul]

lemma orbital_support (hu : u.IsState) {i : ℕ} (hi : 0 < u.ν i) :
    ∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ ‖x‖ → u.G i x = 0 := by
  obtain ⟨R,hR⟩ := hu.compact
  refine ⟨R+1,?_⟩
  filter_upwards [hR,hu.aligned i hi] with x hx ha
  intro hh
  have ho : x ∉ u.occupied := fun h => by linarith [hx h]
  exact ha.symm.trans (by simp [Orbitals.P,ho])

/-- Difference quotients converge in L² in either direction. This uses
the already established weak gradient symbol and Plancherel. -/
theorem delta_limit (hu : u.IsState) {i : ℕ} (hi : 0 < u.ν i) (a : Fin d.toNat)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hn : ∀ n, t n ≠ 0) :
    StrongL2 volume (fun n => delta (whole d) (u.G i) (t n) a) (u.grad i a) := by
  have h1 := hu.h1 i
  have hc := orbital_support hu hi
  have hF : MemLp (u.G i) 2 volume := h1.1
  have hf : Integrable (u.G i) volume := WeakFourier.integrable_of_ae_zero
    (hF.locallyIntegrable one_le_two) hc.choose_spec
  have hg := WeakFourier.integrable_grad h1 hc a
  have : (whole d).vol.IsAddRightInvariant := by change (volume : Measure (Space d)).IsAddRightInvariant; infer_instance
  have hG : MemLp (u.grad i a) 2 volume := (h1.2 a).1
  let D n := delta (whole d) (u.G i) (t n) a
  have hD (n) : MemLp (D n) 2 volume := delta_mem (D := whole d) hF _ _
  have hL (n) : Integrable (D n) volume :=
    ((hf.comp_add_right (t n • axis a)).sub hf).smul (t n)⁻¹
  have he (n) := WeakFourier.plancherel ((hL n).sub hg) ((hD n).sub hG)
  have hb := (WeakFourier.plancherel hg hG).1
  have heq (n) (ξ : Space d) : 𝓕 (D n - u.grad i a) ξ =
      phaseSlope (2*Real.pi*ξ a) (t n) • 𝓕 (u.G i) ξ - 𝓕 (u.grad i a) ξ := by
    rw [transform_sub (hL n) hg,transform_delta hf]
  have hsym := WeakFourier.fourier_grad h1 hf hc a
  apply Closure.integral_to_strong hD hG
  have ht' : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hn⟩
  have hl : Tendsto (fun n => ∫ ξ, ‖𝓕 (D n - u.grad i a) ξ‖^2) atTop (𝓝 0) := by
    rw [← integral_zero (Space d) ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence
      (fun ξ => 4 * ‖𝓕 (u.grad i a) ξ‖^2)
      (fun n => ((he n).1.integrable_norm_pow (p := 2) (by decide)).aestronglyMeasurable)
      ((hb.integrable_norm_pow (p := 2) (by decide)).const_mul _) ?_ ?_
    · intro n
      filter_upwards with ξ
      have hle : ‖phaseSlope (2*Real.pi*ξ a) (t n) • 𝓕 (u.G i) ξ‖ ≤ ‖𝓕 (u.grad i a) ξ‖ := by
        rw [hsym,norm_smul,norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (phaseSlope_le _ _ (hn n)) (norm_nonneg _)
      rw [Real.norm_of_nonneg (sq_nonneg _),heq]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add hle le_rfl)) 2).trans_eq (by ring)
    filter_upwards with ξ
    have h := (((phaseSlope_limit (2*Real.pi*ξ a)).comp ht').smul
      (tendsto_const_nhds (x := 𝓕 (u.G i) ξ))).sub_const (𝓕 (u.grad i a) ξ)
    rw [← hsym, sub_self] at h
    simpa only [heq,Function.comp_def,norm_zero,zero_pow (by decide : 2 ≠ 0)] using h.norm.pow 2
  exact hl.congr fun n => (he n).2

end RoundDrop.TiltCost
