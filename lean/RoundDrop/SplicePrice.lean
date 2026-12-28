-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceIntegral
public import RoundDrop.SpliceFunding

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

open SpinFrame (gradSq)
variable {C₀ H : ℝ} {J : Space d → ℝ}

/-- Numerical bounds to be paid at a single point of the enlarged cube.
Both the derivative and the loss of the matrix act on the old line. -/
structure LocalBill (P : Plan θ Q e u w) (H : ℝ) (x : Space d) (j : ℝ) : Prop where
  pos : 0 ≤ j
  area : x ∈ turnZone Q w → 1/w^2 ≤ j
  heat : x ∈ turnZone Q w → u.kineticAt x / w^2 ≤ j
  normal : x ∈ turnZone Q w → u.D₂ x ≤ j
  loss : x ∈ turnZone Q w → ∀ v, u.P x v = v →
    ‖v‖^2 ≤ ‖P.M x v‖^2 + (2*j)*‖v‖^2
  turn : x ∈ turnZone Q w → (1+w^2) * speedSq P.M x (localLine u x) ≤ j
  slope : gradSq P.b x + ‖fderiv ℝ P.ψ x‖^2 ≤ H*j
  volume : ((Q.cut θ w x ≠ 0 ∧ x ∈ u.occupied) ∨ P.b x ≠ 0 ∨ P.ψ x ≠ 0) →
    1 - Q.cut θ w x ^ 2 * flag u.occupied x - ‖P.b x‖^2 - P.ψ x ^ 2 ≤ H*j

def changeFactor (d : Dim) (C₀ : ℝ) (K : NNReal) :=
  1 + 2*(alpha d)⁻¹ + 2*(d.toNat * (K:ℝ)^2)*C₀ + C₀

def totalFactor (d : Dim) (C₀ : ℝ) (K : NNReal) (H : ℝ) :=
  changeFactor d C₀ K + 2*kappaConst d*C₀ + rhoStarConst d*H + aCost d*H

lemma change_pos (h : 0 < C₀) : 0 < changeFactor d C₀ K := by
  have := alpha_pos d
  unfold changeFactor
  positivity

lemma total_pos (h : 0 < C₀) (hh : 0 < H) : 0 < totalFactor d C₀ K H := by
  have := change_pos (d := d) (K := K) h
  have := kappaConst_pos d
  have := rhoStarConst_pos d
  have : 0 < aCost d := exchangeDensity_pos d
  unfold totalFactor
  positivity

lemma normal_nn (hu : u.IsState) (x : Space d) : 0 ≤ u.D₂ x :=
  tsum_nonneg fun i => mul_nonneg (hu.weights i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

namespace Plan

variable (P : Plan θ Q e u w)

lemma inner_bill (hw : 1 ≤ w) (hθ : LipschitzWith K θ.θ)
    (h₀ : 0 < C₀) (hu : u.IsState) (hr : ∀ᵐ x ∂volume, u.rho x ≤ C₀)
    (hg : Sea P.b G) :
    ∀ᵐ x ∂volume, ∀ j, LocalBill P H x j →
      priced (P.patch hu) ((P.assembly hu G).P x) x ≤
        priced (start hu θ Q w) (localLine u x) x + changeFactor d C₀ K*j ∧
      Q.cut θ w x^2*u.rho x ≤ (P.patch hu).rho x + 2*C₀*j := by
  let F := start hu θ Q w
  have hp : ∀ᵐ x ∂volume, splitLine ((P.assembly hu G).P x) := by
    filter_upwards [(P.ready hw hu hg).unit] with x hx
    rw [Frame.P]
    split
    · exact split_unit (hx (by assumption))
    exact split_zero
  filter_upwards [hr,hp,P.patch_equal hw hu,P.patch_priced hw hu hg,
    start_fixes hu θ Q w,start_mass hu θ Q w,P.mass_loss hu,
    cut_crude hu hθ Q hw,cut_perp hu (Q.cut θ w)] with x hx hsplit
      hequal hle hfix hmass hloss hcrude hperp j bill
  have hj := bill.pos
  by_cases ht : x ∈ turnZone Q w
  · have hw' : 0 < w := by linarith
    have hc : F.rho x ≤ C₀ := hmass.trans_le
      ((mul_le_of_le_one_left (hu.density_nonneg x)
        (pow_le_one₀ (cut_range θ Q w x).1 (cut_range θ Q w x).2)).trans hx)
    have hml := hloss _ (bill.loss ht)
    refine ⟨?_, hmass.symm.le.trans (hml.trans (add_le_add le_rfl ?_))⟩
    · have hα := alpha_pos d
      have hmod := raw_fit F (M := P.M) (localLine u x) hfix (P.contraction x)
        (by positivity : 0 < 1/w^2)
      rw [one_div_one_div] at hmod
      have hs : (1+w^2)*speedSq P.M x (localLine u x)*F.rho x ≤ j*C₀ :=
        mul_le_mul (bill.turn ht) hc (sq_pos _) hj
      have hk : raw F x ≤ priced F (localLine u x) x + j := by
        refine hperp.trans_le (add_le_add le_rfl (le_trans
          (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (normal_nn hu x))
            (sub_le_self _ (alpha_pos d).le)) ?_))
        exact (mul_le_of_le_one_left (normal_nn hu x)
          (pow_le_one₀ (cut_range θ Q w x).1 (cut_range θ Q w x).2)).trans (bill.normal ht)
      have hh : 1/w^2 * raw F x ≤
          (2*(alpha d)⁻¹ + 2*(d.toNat*(K:ℝ)^2)*C₀)*j := by
        refine (mul_le_mul_of_nonneg_left hcrude (by positivity : 0 ≤ 1/w^2)).trans ?_
        have h₁ := mul_le_mul_of_nonneg_left (bill.heat ht) (by positivity :
          0 ≤ 2*(alpha d)⁻¹)
        have h₂ := mul_le_mul_of_nonneg_left
          (mul_le_mul (bill.area ht) hx (hu.density_nonneg x) hj)
          (by positivity : 0 ≤ 2*(d.toNat*(K:ℝ)^2))
        simp only [div_eq_mul_inv] at h₁ h₂ ⊢
        linarith only [h₁,h₂]
      refine (priced_le hsplit (P.patch hu) x).trans ?_
      change raw (F.modify P.M) x ≤ priced F _ x + _
      unfold changeFactor
      linarith only [hmod,hs,hk,hh]
    · rw [mul_right_comm (2:ℝ) C₀]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
  have ha := change_pos (d := d) (K := K) h₀
  refine ⟨(hle ht).trans (le_add_of_nonneg_right (mul_nonneg ha.le hj)),?_⟩
  rw [← hmass,Frame.rho,Frame.rho,(hequal ht).1]
  exact le_add_of_nonneg_right (by positivity)

lemma volume_bill {x : Space d} {j : ℝ} (hj : LocalBill P H x j) (hh : 0 < H)
    (hu : u.IsState) (G : Frame d Coeff)
    (hs : x ∈ (P.assembly hu G).occupied →
      (Q.cut θ w x ≠ 0 ∧ x ∈ u.occupied) ∨ P.b x ≠ 0) :
    flag ((P.assembly hu G).occupied ∪ {x | P.ψ x ≠ 0}) x -
        Q.cut θ w x ^ 2 * flag u.occupied x - ‖P.b x‖^2 - P.ψ x^2 ≤ H*j := by
  by_cases he : x ∈ (P.assembly hu G).occupied ∪ {x | P.ψ x ≠ 0}
  · rw [flag,Set.indicator_of_mem he]
    apply hj.volume
    rcases he with he|he
    · exact (hs he).imp_right Or.inl
    exact Or.inr (Or.inr he)
  rw [flag,Set.indicator_of_notMem he]
  have hp : 0 ≤ flag u.occupied x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  linarith only [mul_nonneg hh.le hj.pos,mul_nonneg (sq_nonneg (Q.cut θ w x)) hp,
    sq_nonneg ‖P.b x‖,sq_nonneg (P.ψ x)]

end Plan
end RoundDrop.Splice
