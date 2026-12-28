-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesFrequency

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces.Packets
open Set Splice
open scoped Classical

open HubbardSurface.Sec1
variable {d : Dim} {ψ : Space d → ℝ} {z : Spinor} {L : NNReal}

/-- A fixed Parseval family for the Fermi ball. -/
def axes (d : Dim) : Axes (BandSpace (frequencies d)) := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let E := BandSpace (frequencies d)
  have hs : TopologicalSpace.SeparableSpace E :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℂ 2 (frequencies d)))
  exact (diagonal_axes (0 : E →L[ℂ] E) isCompactOperator_zero
    (by intro x y; simp)).choose

/-- A compactly cut-off sea in a fixed spin line. -/
def sea (hl : LipschitzWith L ψ) (hc : HasCompactSupport ψ) (hz : ‖z‖ = 1) : Columns d :=
  (sea_family hl hc hz).columns (axes d)

variable (hl : LipschitzWith L ψ) (hc : HasCompactSupport ψ) (hz : ‖z‖ = 1)
  (n : Space d → Direction)

lemma sea_density : ((sea hl hc hz).frame n).rho =ᵐ[volume]
    (fun x => rhoStarConst d * ψ x ^ 2) := by
  refine ((sea_family hl hc hz).rho_eq (axes d) n).trans ?_
  filter_upwards with x
  simp only [mode,norm_smul,plane_norm,hz,mul_one,Real.norm_eq_abs,sq_abs,integral_const,
    freq_mass,smul_eq_mul]

lemma sea_response {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    ‖response ((sea hl hc hz).frame n).A v‖^2 =
      ∫ ξ in band d (kappaConst d), ‖∫ x, ⟪mode ψ z x ξ,v x⟫_ℂ‖^2 :=
  (sea_family hl hc hz).response_eq (axes d) n hv

lemma mode_fix {x : Space d} {P : Line} (hp : ψ x ≠ 0 → P z = z) (ξ : Space d) :
    P (mode ψ z x ξ) = mode ψ z x ξ := by
  by_cases h : ψ x = 0
  · simp [mode,h]
  simp only [mode,plane,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,hp h]

lemma sea_fix (P : Space d → Line) (hp : ∀ᵐ x ∂volume, ψ x ≠ 0 → P x z = z) :
    ∀ᵐ x ∂volume, ∀ w, P x (((sea hl hc hz).frame n).A x w) =
      ((sea hl hc hz).frame n).A x w := by
  refine (sea hl hc hz).fixes n P fun i => ?_
  filter_upwards [hp,slice (mode_square hl hc hz)] with x hx hm
  change P x (coefficient ((axes d).vec i) (mode ψ z x)) = _
  rw [← coeff_map _ hm, show (P x) ∘ mode ψ z x = mode ψ z x from funext (mode_fix hx)]
  rfl

lemma slope_fix (hn : ∀ x, 0 ≤ ψ x) {x : Space d} {P : Line}
    (hp : ψ x ≠ 0 → P z = z) (a : Fin d.toNat) (ξ : Space d) :
    P (slope ψ z a x ξ) = slope ψ z a x ξ := by
  by_cases he : ψ x = 0
  · have hmin : IsLocalMin ψ x := Eventually.of_forall fun y => he.trans_le (hn y)
    simp [slope,he,hmin.fderiv_eq_zero]
  simp only [slope,plane,map_smul,hp he]

lemma slope_cost (hn : ∀ x, 0 ≤ ψ x) {x : Space d} {P : Line}
    (hp : ψ x ≠ 0 → P z = z) (ξ : Space d) (hz : ‖z‖ = 1) :
    (∑ a, term d P (slope ψ z a x ξ)) =
      ‖fderiv ℝ ψ x‖^2 + ψ x ^ 2 * OptimalBalls.kin ξ := by
  simp only [term,slope_fix hn hp,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,add_zero,slope_total hz]

/-- The sharp local kinetic trace. The projection can be arbitrary off the sea. -/
theorem sea_cost (hn : ∀ x, 0 ≤ ψ x) (P : Space d → Line)
    (hp : ∀ᵐ x ∂volume, ψ x ≠ 0 → P x z = z) :
    ∀ᵐ x ∂volume, (∑ a, costSq d (P x) (((sea hl hc hz).frame n).D a x)) =
      rhoStarConst d * ‖fderiv ℝ ψ x‖^2 +
      (kappaConst d * rhoStarConst d - aCost d) * ψ x ^ 2 := by
  filter_upwards [hp,(sea_family hl hc hz).cost_eq (axes d) n] with x hx he
  rw [sea,he (P x)]
  simp_rw [fun ξ => slope_cost hn hx ξ hz]
  rw [integral_add (integrable_const _) ((freq_int d).const_mul _),
    integral_const,smul_eq_mul,freq_mass,integral_const_mul,freq_moment,mul_comm (ψ x ^ 2)]

end Faces.Packets
end RoundDrop
