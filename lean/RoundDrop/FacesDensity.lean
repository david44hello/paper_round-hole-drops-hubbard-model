-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesResolution
public import RoundDrop.FacesSea

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set
open scoped FourierTransform

variable {d : Dim} {c : Layer d} {u : Orbitals d} {hc : c.Valid}

lemma Diagonal.mass (h : Diagonal c hc u) : Summable u.ν :=
  Summable.of_nonneg_of_le h.nonneg (fun i => le_mul_of_one_le_right (h.nonneg i)
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _))) h.finite

lemma layer_formula (hc : c.Valid) (hcs : HasCompactSupport c.ψ)
    {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    c.gammaForm (hf.toLp f) (hc.cut _) =
      c.core.gammaForm f + ∫ ξ in band d (kappaConst d), intensity c f ξ := by
  let w := hf.toLp f
  have he : c.core.gammaForm w = c.core.gammaForm f := by
    apply tsum_congr
    intro i
    have hi : (∫ x, ⟪c.core.G i x,w x⟫_ℂ) = ∫ x, ⟪c.core.G i x,f x⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [show w x = f x from hx]
    rw [hi]
  change c.core.gammaForm w + seaForm _ _ = _
  rw [he]
  congr 1
  obtain ⟨_,hl⟩ := hc.lip
  have hi := ((Lp.memLp w).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hl.continuous hcs
  have heq (ξ : Space d) :
      𝓕 (fun x => c.ψ x • w x) ξ = 𝓕 (fun x => c.ψ x • f x) ξ := by
    rw [Real.fourier_eq,Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [show w x = f x from hx]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Plancherel.forward_ae hi (hc.cut w))] with ξ hξ
  rw [intensity,hξ,heq]

/-- Response formula on raw tests for a coefficient space with a continuous
Fermi-ball component. The frequency variable is in cycles per unit length. -/
theorem layer_packet_formula (hc : c.Valid) (hcs : HasCompactSupport c.ψ)
    {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    c.gammaForm (hf.toLp f) (hc.cut _) = c.core.gammaForm f +
      ∫ ξ in band d (kappaConst d), ‖∫ x, ⟪packet c ξ x,f x⟫_ℂ‖^2 := by
  rw [layer_formula hc hcs hf]
  obtain ⟨_,hl⟩ := hc.lip
  have hi := (hf.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
    hl.continuous hcs
  simp_rw [intensity,packet_fourier hc hi]

lemma Diagonal.test_formula (h : Diagonal c hc u) (hcs : HasCompactSupport c.ψ)
    {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    u.gammaForm f = c.core.gammaForm f + ∫ ξ in band d (kappaConst d), intensity c f ξ :=
  (h.resolution f hf).tsum_eq.trans (layer_formula hc hcs hf)

/-- The diagonal of the density matrix is determined by the local traces
against arbitrary measurable cutoffs. -/
theorem density_trace (d : Dim) : DensityTrace d := by
  intro c hc hcs u hu
  obtain ⟨ι,B,_⟩ := exists_hilbertBasis ℂ (Wave d)
  have h1 {A} (hA : MeasurableSet A) :=
    basis_trace B u hu.nonneg (fun i => (hu.h1 i).1) (fun i hi => by
      simpa using hu.gram i i hi hi) hu.mass hA
  have h2 {A} (hA : MeasurableSet A) :=
    basis_trace B c.core (fun i => (hc.state.weights i).1) (fun i => (hc.state.h1 i).1)
      (fun i hi => by simpa using hc.state.gram i i hi hi) hc.state.mass_sum hA
  have hs : Integrable (fun x => c.ψ x ^ 2) volume := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (profile_mem hc hcs).integrable_norm_pow (p := 2) (by decide)
  have ha := hs.const_mul (rhoStarConst d)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A hA _ => (h1 hA).1) (fun A hA _ => (h2 hA).1.add ha.integrableOn)
  intro A hA _
  simp only [Pi.add_apply]
  rw [integral_add (h2 hA).1 ha.integrableOn,integral_const_mul]
  have he := (h1 hA).2
  simp_rw [fun i => hu.test_formula hcs (localTest_mem hA (B i))] at he
  exact he.unique ((h2 hA).2.add (sea_trace B hc hcs hA))

theorem upper_trials (he : Expansion d) (hk : KineticTrace d) : FaceTrials d :=
  trials he (density_trace d) hk

end Faces
end RoundDrop
