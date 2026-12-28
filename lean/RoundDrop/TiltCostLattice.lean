-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardFerro.Excess.LatticeJ
public import HubbardRegion.Size.Fraction

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

abbrev Site (d : Dim) := Fin d.toNat → ℤ

/-- A lattice density matrix in the normalization of the earlier pair estimates. -/
structure Sample (d : Dim) where
  Ω : Finset (Site d)
  χ : Site d → Fin 2 → ℂ
  Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ
  unit : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1
  valid : IsAdmissibleGamma Ω χ Γ

namespace Sample

variable (A : Sample d)

/-- The mesh is 1/R. Only one dyadic block of bond lengths is needed. -/
def kinetic (R : ℝ) (s : ℕ) := R^2 * momTrace (multiW d 1 s) A.Ω A.Γ
def normal (R : ℝ) (s : ℕ) := R^2 * turnW d 1 s A.Ω A.χ A.Γ
def vol (R : ℝ) := (R^d.toNat)⁻¹ * A.Ω.card
def mass := A.Γ.trace.re
def shift (R : ℝ) (y : Site d) :=
  (R^d.toNat)⁻¹ * ∑' x : Site d, ∑ a : Fin 3,
    (magField A.Ω A.χ (x+y) a - magField A.Ω A.χ x a)^2

end Sample

def short (R : ℝ) (y : Site d) :=
  (∑ j, (y j : ℝ)^2) ≤ R^2 * (4 * d.toReal)

def factor (d : Dim) := 4 * (1 + kappaConst d * (4 * d.toReal))

lemma factor_pos (d : Dim) : 0 < factor d := by
  have := kappaConst_pos d
  have := dim_toReal_pos d
  unfold factor
  positivity

lemma shift_bound (A : Sample d) {R μ : ℝ} (hr : 0 < R) (hm : 0 < μ)
    (he : R^2 = kappaConst d / μ) {y : Site d} (hy : short R y) :
    A.shift R y ≤ (R^d.toNat)⁻¹ * (factor d * boundaryB d μ A.Ω A.χ) := by
  have hb : 0 ≤ boundaryB d μ A.Ω A.χ := by
    apply integral_nonneg
    intro K
    exact mul_nonneg (le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm.le)
      zero_le_one) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hμ : μ * R^2 = kappaConst d := (mul_comm _ _).trans ((eq_div_iff hm.ne').mp he)
  unfold Sample.shift
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Excess.lemma_2_2_part_a d hm A.Ω A.χ y).trans
    (mul_le_mul_of_nonneg_right ?_ hb)
  have h := mul_le_mul_of_nonneg_left hy hm.le
  rw [← mul_assoc, hμ] at h
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by norm_num)

/-- Uniform estimate before the continuum limit. The two limits have different
thresholds. First choose the relative pressure error, then the block scale η,
and only then the mesh. -/
def Estimate (d : Dim) (c ε R : ℝ) (s : ℕ) : Prop :=
  ∀ (A : Sample d) (y : Site d), short R y →
    thetaVal d * A.normal R s + c * A.shift R y ≤
      A.kinetic R s - kappaConst d * A.mass +
        (1 + ε) * exchangeDensity d.toNat * A.vol R

theorem lattice_bound (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ μ₀ : ℝ, 0 < μ₀ ∧
      ∀ (μ R : ℝ) (s : ℕ), 0 < μ → μ ≤ μ₀ → 0 < R → R^2 = kappaConst d / μ →
        1 ≤ s → η / 2 ≤ Real.sqrt μ * (2 ^ (1:ℕ) * s) →
        Real.sqrt μ * (2 ^ (1:ℕ) * s) ≤ η → Estimate d c ε R s := by
  obtain ⟨b, C, hb, _, hpair⟩ := Excess.lemma_2_1_proved d
  have hf := factor_pos d
  have ha := exchangeDensity_pos d
  have hL := fermiL1_pos d
  let c := b * exchangeDensity d.toNat / (fermiL1 d * factor d)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨η₁,h₁,hp⟩ := hpair 1 le_rfl
  obtain ⟨η₂,h₂,hf'⟩ := Excess.fermi_rho_and_negE_asymp d 1 le_rfl hε
  refine ⟨min η₁ η₂,lt_min h₁ h₂,fun η hη hη' => ?_⟩
  obtain ⟨μ₁,hm₁,hp'⟩ := hp η hη (le_min_iff.mp hη').1
  obtain ⟨μ₂,hm₂,hq'⟩ := hf' η hη (le_min_iff.mp hη').2
  refine ⟨min μ₁ μ₂,lt_min hm₁ hm₂,fun μ R s hm hm' hr he hs hlo hhi A y hy => ?_⟩
  have hp0 := (hp' μ s hm (le_min_iff.mp hm').1 hs hlo hhi A.Ω A.χ A.Γ A.unit A.valid).1
  have ht := (Excess.excessX_eq_pos_neg_sub_turnW d 1 s le_rfl hs μ A.Ω A.χ A.unit A.Γ
    A.valid).2
  have hp1 := (le_add_of_nonneg_right (mul_nonneg hb.le ht)).trans hp0
  have hq := (abs_le.mp (hq' μ s hm (le_min_iff.mp hm').2 hs hlo hhi).2).2
  have hq0 : (∫ p, negPartE d 1 s μ p) ≤ (1 + ε) * (fermiL1 d * μ ^ (1 + d.toReal/2)) := by
    linarith only [hq]
  have hq1 := mul_le_mul_of_nonneg_left hq0 (Nat.cast_nonneg (α := ℝ) A.Ω.card)
  have hscale := Size.chemical_scale hr μ hm he
  have had : c * factor d = b / fermiL1 d * exchangeDensity d.toNat := by
    unfold c
    field_simp
  have hshift : c * A.shift R y ≤
      R^2 * (b * μ^(1 + d.toReal/2) * boundaryB d μ A.Ω A.χ) := by
    refine (mul_le_mul_of_nonneg_left (shift_bound A hr hm he hy) hc.le).trans_eq ?_
    calc
      _ = (c * factor d) * (R^d.toNat)⁻¹ * boundaryB d μ A.Ω A.χ := by ring
      _ = _ := by rw [had, mul_assoc (b / _), ← hscale]; field_simp
  have hμ : R^2 * μ = kappaConst d := (eq_div_iff hm.ne').mp he
  have hx := mul_le_mul_of_nonneg_left (hp1.trans (add_le_add le_rfl hq1)) (sq_nonneg R)
  unfold formQ at hx
  unfold Sample.kinetic Sample.normal Sample.mass Sample.vol
  rw [← hμ]
  linarith only [hx,hshift,congrArg (fun t => (1+ε) * t * (A.Ω.card:ℝ)) hscale]

/-- Mesh choice compatible with both small parameters of the pair estimates.
The whole block [s,2s) shrinks to zero in physical units. -/
theorem fine_mesh (d : Dim) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ (N : ℕ) (B : ℝ → ℝ),
      ∃ (R : ℝ) (s : ℕ), 0 < R ∧ 1 ≤ s ∧ N ≤ s ∧ (s:ℝ)/R ≤ δ ∧
        B ((s:ℝ)/R) ≤ R ∧ Estimate d c ε R s := by
  obtain ⟨c,hc,h⟩ := lattice_bound d
  refine ⟨c,hc,fun ε δ hε hδ N B => ?_⟩
  obtain ⟨η₀,hη₀,hh⟩ := h ε hε
  have hk := kappaConst_pos d
  let η := min η₀ (2 * Real.sqrt (kappaConst d) * δ)
  have hη : 0 < η := lt_min hη₀ (by positivity)
  obtain ⟨μ₀,hμ₀,hm⟩ := hh η hη (min_le_left _ _)
  let ρ := η / (2 * Real.sqrt (kappaConst d))
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨s,hlarge⟩ := exists_nat_gt (max (max (η / Real.sqrt μ₀) (N:ℝ)) (B ρ * ρ))
  obtain ⟨hh',hB⟩ := max_lt_iff.mp hlarge
  obtain ⟨hs,hN⟩ := max_lt_iff.mp hh'
  have hs' : (0:ℝ) < s := lt_trans (by positivity) hs
  have hs₀ : 1 ≤ s := Nat.cast_pos.mp hs'
  let t := η / (2*s)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (2*s) = η := div_mul_cancel₀ _ (by positivity)
  have ht₀ : t^2 ≤ μ₀ := by
    have h1 := (div_lt_iff₀ (Real.sqrt_pos.mpr hμ₀)).mp hs
    have h2 : t ≤ Real.sqrt μ₀ := (div_le_iff₀ (by positivity : (0:ℝ) < 2*s)).mpr
      (by linarith only [h1,hη])
    exact (pow_le_pow_left₀ ht.le h2 2).trans_eq (Real.sq_sqrt hμ₀.le)
  let R := Real.sqrt (kappaConst d) / t
  have hr : 0 < R := by unfold R; positivity
  have he : R^2 = kappaConst d / t^2 := by unfold R; rw [div_pow,Real.sq_sqrt hk.le]
  have hh' : Real.sqrt (t^2) * (2 ^ (1:ℕ) * s) = η := by
    rw [Real.sqrt_sq ht.le,pow_one,ht']
  have hratio : (s:ℝ) / R = ρ := by
    unfold R t ρ
    field_simp
  have hb : B ((s:ℝ)/R) ≤ R := by
    rw [hratio]
    apply le_of_mul_le_mul_right _ hρ
    exact hB.le.trans_eq (by rw [← hratio,mul_div_cancel₀ _ hr.ne'])
  refine ⟨R,s,hr,hs₀,Nat.cast_le.mp hN.le,?_,hb,hm _ _ _ (pow_pos ht _) ht₀ hr he hs₀
    (by rw [hh']; linarith) hh'.le⟩
  rw [div_le_iff₀ hr]
  unfold R
  rw [← mul_div_assoc,le_div_iff₀ ht]
  linarith only [ht',show η ≤ 2 * Real.sqrt (kappaConst d) * δ from min_le_right _ _]

end RoundDrop.TiltCost
