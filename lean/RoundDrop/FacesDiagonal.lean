-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesBound

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set SpinFrame
open scoped FourierTransform Classical

variable {d : Dim} {c : Layer d} {u : Orbitals d}

/-- Positive H¹ spectral expansion, with no Pauli bound or line constraint
on its eigenvectors. A test uses its L² class on the right. -/
structure Diagonal (c : Layer d) (hc : c.Valid) (u : Orbitals d) : Prop where
  nonneg : ∀ i, 0 ≤ u.ν i
  h1 : ∀ i, H1 (whole d) (u.G i) (u.grad i)
  gram : ∀ i j, 0 < u.ν i → 0 < u.ν j →
    (∫ x, ⟪u.G i x, u.G j x⟫_ℂ) = if i = j then 1 else 0
  finite : Summable u.traceH1
  resolution : ∀ f : Space d → Spinor, ∀ h : MemLp f 2 volume,
    HasSum (fun i => u.ν i * ‖∫ x, ⟪u.G i x, f x⟫_ℂ‖ ^ 2)
      (c.gammaForm (h.toLp f) (hc.cut _))

private lemma fourier_null {p : Direction} {f : Space d → Spinor}
    (hi : Integrable f volume) (he : ∀ᵐ x ∂volume, pauliProject p (f x) = 0)
    (ξ : Space d) : pauliProject p (𝓕 f ξ) = 0 := by
  let L : Spinor →ₗ[ℂ] Spinor := {
    toFun := pauliProject p
    map_add' := pauliProject_add p
    map_smul' := pauliProject_smul p }
  let T := L.toContinuousLinearMap
  change T (𝓕 f ξ) = 0
  rw [Real.fourier_eq, ← T.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).mpr hi)]
  apply integral_eq_zero_of_ae
  filter_upwards [he] with x hx
  change T _ = 0
  rw [Circle.smul_def,map_smul,show T (f x) = 0 from hx,smul_zero]

theorem gamma_null (hc : c.Valid) (hcs : HasCompactSupport c.ψ) (v : Wave d)
    (he : ∀ᵐ x ∂volume, c.P x (v x) = 0) : c.gammaForm v (hc.cut _) = 0 := by
  have hcore : c.core.gammaForm v = 0 := by
    refine le_antisymm ((hc.bound _ (Lp.memLp v)).trans_eq ?_)
      (tsum_nonneg fun i => mul_nonneg (hc.state.weights i).1 (sq_nonneg _))
    apply integral_eq_zero_of_ae
    filter_upwards [he] with x hx
    simp [hx]
  rw [Layer.gammaForm,hcore,zero_add,seaForm]
  obtain ⟨_,hl⟩ := hc.lip
  have hi := ((Lp.memLp v).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hl.continuous hcs
  have hz : ∀ᵐ x ∂volume, pauliProject c.p (c.ψ x • v x) = 0 := by
    filter_upwards [he] with x hx
    by_cases h : c.ψ x = 0
    · simp [h, pauliProject_zero_right]
    rw [layer_projection,ite_eq_left h] at hx
    rw [pauliProject_real_smul,hx,smul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae (Plancherel.forward_ae hi (hc.cut v))] with ξ hξ
  rw [hξ,fourier_null hi hz]
  simp

lemma projected (hc : c.Valid) {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    MemLp (fun x => c.P x (f x)) 2 volume := by
  have hp : MemLp (fun x => pauliProject c.p (f x)) 2 volume := by
    refine hf.mono ?_ (Eventually.of_forall fun x => pauliProject_norm_le hc.unit _)
    have h0 : AEMeasurable (fun _ : Space d => c.p) volume := aemeasurable_const
    exact (Smooth.proj_smooth.continuous.measurable.comp_aemeasurable
      (h0.prodMk hf.aemeasurable)).aestronglyMeasurable
  obtain ⟨_,hl⟩ := hc.lip
  have hz : MeasurableSet {x | c.ψ x ≠ 0} :=
    (isClosed_eq hl.continuous continuous_const).isOpen_compl.measurableSet
  simp_rw [layer_projection]
  exact MemLp.piecewise hz.nullMeasurableSet (hp.restrict _) ((hc.state.projected hf).restrict _)

lemma unit_spin (hc : c.Valid) : ∀ᵐ x ∂volume, x ∈ c.occupied → ‖c.spin x‖ = 1 := by
  filter_upwards [hc.state.unit] with x hx ho
  by_cases h : c.ψ x = 0
  · simp only [Layer.spin,h,ne_eq,not_true_eq_false,ite_false]
    exact hx (ho.resolve_right fun hh => hh h)
  simpa [Layer.spin,h] using hc.unit

namespace Diagonal
variable {hc : c.Valid} (h : Diagonal c hc u)
include h

lemma term_le (i : ℕ) {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    u.ν i * ‖∫ x, ⟪u.G i x, f x⟫_ℂ‖ ^ 2 ≤ c.gammaForm (hf.toLp f) (hc.cut _) := by
  have hs := h.resolution f hf
  exact (hs.summable.le_tsum i (fun j _ => mul_nonneg (h.nonneg j) (sq_nonneg _))).trans_eq hs.tsum_eq

lemma weights (i : ℕ) : u.ν i ∈ Icc (0:ℝ) 1 := by
  refine ⟨h.nonneg i,?_⟩
  rcases (h.nonneg i).eq_or_lt with hz|hp
  · rw [← hz]
    exact zero_le_one
  have hf : MemLp (u.G i) 2 volume := (h.h1 i).1
  have hg : (∫ x, ⟪u.G i x, u.G i x⟫_ℂ) = 1 := by simpa using h.gram i i hp hp
  have hn : (∫ x, ‖u.G i x‖^2) = 1 := by
    have hh := integral_re (Ortho.pairing hf hf)
    rw [hg] at hh
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re, Complex.one_re] at hh
    exact hh
  have hb := (h.term_le i hf).trans (contraction hc _).2
  rw [wave_norm hf.coeFn_toLp,hn,hg,norm_one,one_pow,mul_one] at hb
  exact hb

/-- The common line is forced by the kernel of the quadratic form,
including in the part of the core where the sea amplitude vanishes. -/
lemma alignment (hcs : HasCompactSupport c.ψ) (i : ℕ) (hi : 0 < u.ν i) :
    ∀ᵐ x ∂volume, c.P x (u.G i x) = u.G i x := by
  let f (x) := u.G i x - c.P x (u.G i x)
  have hg : MemLp (u.G i) 2 volume := (h.h1 i).1
  have hf : MemLp f 2 volume := hg.sub (projected hc hg)
  have hz : ∀ᵐ x ∂volume, c.P x (f x) = 0 := by
    filter_upwards [unit_spin hc] with x hx
    by_cases ho : x ∈ c.occupied
    · simp [f,Layer.P,ho,pauliProject_sub,pauliProject_idem (hx ho)]
    simp [Layer.P,ho]
  have h0 := h.term_le i hf
  rw [gamma_null hc hcs _ (by
    filter_upwards [hz,hf.coeFn_toLp] with x hx hx'
    rwa [hx'])] at h0
  have hzero : (∫ x, ⟪u.G i x, f x⟫_ℂ) = 0 := by
    by_contra hn
    exact (mul_pos hi (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge h0
  have hmass : (∫ x, ‖f x‖^2) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← hzero,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    have hp : ⟪c.P x (u.G i x), f x⟫_ℂ = 0 := by
      by_cases ho : x ∈ c.occupied
      · simp only [Layer.P,ite_eq_left ho] at hx ⊢
        rw [← pauliProject_self_adjoint,hx,inner_zero_right]
      simp [Layer.P,ho]
    calc
      _ = ⟪f x, f x⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
      _ = _ := by
        change ⟪u.G i x - c.P x (u.G i x), f x⟫_ℂ = _
        rw [inner_sub_left,hp,sub_zero]
  have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖)
    (hf.integrable_norm_pow (p := 2) (by decide))).mp hmass
  filter_upwards [he] with x hx
  have hfx : f x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact (sub_eq_zero.mp hfx).symm

end Diagonal
end Faces
end RoundDrop
