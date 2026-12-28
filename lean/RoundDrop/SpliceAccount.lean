-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SplicePrice

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open HubbardSurface.Sec1
open scoped Classical
variable {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d} {w : ℝ}
  {G : Frame d Coeff} {K : NNReal}

variable {C₀ H : ℝ} {J : Space d → ℝ}

namespace Plan

variable (P : Plan θ Q e u w)

/-- Add the anisotropic energy of the edited state and the kinetic cost
of the compact sea, keeping the exact pressure term in the volume. -/
lemma price_le (hw : 1 ≤ w) (hθ : LipschitzWith K θ.θ) (h₀ : 0 < C₀)
    (hu : u.IsState) (hr : ∀ᵐ x ∂volume, u.rho x ≤ C₀) (hg : Sea P.b G) (hh : 0 < H) :
    ∀ᵐ x ∂volume, ∀ j, LocalBill P H x j →
      (P.assembly hu G).price P.ψ x ≤ charge hu (Q.cut θ w) x + totalFactor d C₀ K H * j := by
  have hk := (kappaConst_pos d).le
  have ha : 0 ≤ aCost d := (exchangeDensity_pos d).le
  have hρ := (rhoStarConst_pos d).le
  filter_upwards [P.inner_bill (H := H) hw hθ h₀ hu hr hg,
    P.assembly_support hu hg,(P.ready hw hu hg).unit,hg.grad,hg.density]
      with x hpatch hs hn hgrad hm j hj
  let F := P.assembly hu G
  have hp : splitLine (F.P x) := by
    rw [Frame.P]
    split
    · exact split_unit (hn (by assumption))
    exact split_zero
  have hke : F.kinetic x =
      priced (P.patch hu) (F.P x) x + priced G (F.P x) x :=
    Frame.combine_cost _ _ _ _ _
  have hre : F.rho x = (P.patch hu).rho x + rhoStarConst d * ‖P.b x‖^2 :=
    (Frame.combine_rho _ _ _ _).trans (congrArg (_ + ·) hm)
  obtain ⟨h₁,h₂⟩ := hpatch j hj
  have h₃ := (priced_le hp G x).trans_eq hgrad
  have h₄ := mul_le_mul_of_nonneg_left (P.volume_bill hj hh hu G hs) ha
  have h₅ := mul_le_mul_of_nonneg_left hj.slope hρ
  have h₆ := mul_le_mul_of_nonneg_left h₂ hk
  change F.kinetic x - kappaConst d * F.rho x + rhoStarConst d * ‖fderiv ℝ P.ψ x‖^2 +
    aCost d * (flag (F.occupied ∪ {y | P.ψ y ≠ 0}) x - P.ψ x^2) ≤
      priced (start hu θ Q w) (localLine u x) x -
        kappaConst d * (Q.cut θ w x^2 * u.rho x) +
        aCost d * Q.cut θ w x^2 * flag u.occupied x + totalFactor d C₀ K H * j
  rw [hke,hre,totalFactor]
  linarith only [h₁,h₃,h₄,h₅,h₆]

/-- Actual layer and cost from a pointwise majorant, including the
interior equality of the quadratic form on all L² tests. -/
theorem attain (hw : 1 ≤ w) (hs : 32*w^2 ≤ Q.s) (hθ : LipschitzWith K θ.θ)
    (h₀ : 0 < C₀) (hu : u.IsState) (hr : ∀ᵐ x ∂volume, u.rho x ≤ C₀)
    (hh : 0 < H) (hi : IntegrableOn J (Q.inside w) volume)
    (hb : ∀ᵐ x ∂volume, x ∈ Q.inside w → LocalBill P H x (J x)) :
    ∃ c : Layer d, Q.followsWall e w c ∧ Q.retains w u c ∧
      c.energyIn (Q.inside w) ≤ u.cutoffEnergy (Q.cut θ w) +
        totalFactor d C₀ K H * (∫ x in Q.inside w, J x) := by
  obtain ⟨G,hg⟩ := sea P.lipB.choose_spec P.compact P.envelope_le
  obtain ⟨c,hc,hv,he⟩ := P.build hw hu hg
  refine ⟨c,hc,hv,?_⟩
  have hc' : MeasurableSet (Q.inside w) :=
    measurableSet_lt measurable_const (Shell.depth_lip Q).continuous.measurable
  have hi' := (charge_int hu θ Q hw).integrableOn (s := Q.inside w)
  have he' := hi.const_mul (totalFactor d C₀ K H)
  rw [he,charge_inside hu θ Q hw,← integral_const_mul,← integral_add hi' he']
  refine integral_mono_ae (P.price_int hw hs hu hg) (hi'.add he') ?_
  filter_upwards [ae_restrict_mem hc',ae_restrict_of_ae hb,
    ae_restrict_of_ae (P.price_le hw hθ h₀ hu hr hg hh)] with x hx hbill hcost
  exact hcost (J x) (hbill hx)

end Plan
end RoundDrop.Splice
