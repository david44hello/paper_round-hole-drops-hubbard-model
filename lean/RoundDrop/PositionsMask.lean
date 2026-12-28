-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsReady

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.Expanding

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Discrete HubbardRegion.Large HubbardRegion.Orbital
open HubbardSurface.Sec1 HubbardSurface.Sec5
variable {W R M E ε C ζ η : ℝ} {t : Sample}

open HubbardDoping.Body
variable {V : Type} [DecidableEq V]

/-- A spatial cutoff and the part of the measured set where it is one. -/
structure Mask (V : Type) [DecidableEq V] where
  Ω : Finset V
  core : Finset V
  sub : core ⊆ Ω
  h : V → ℝ
  range : ∀ x, h x ∈ Set.Icc (0:ℝ) 1
  full : ∀ x ∈ core, h x = 1

namespace Mask
variable (m : Mask V)

def kept := m.Ω.filter (fun x => m.h x ≠ 0)
def tap (X : Finset V) := if X ⊆ m.Ω then ∏ x ∈ X, m.h x else 0

lemma bounds (X : Finset V) : m.tap X ∈ Set.Icc (0:ℝ) 1 := by
  unfold tap
  split
  · exact ⟨Finset.prod_nonneg fun i _ => (m.range i).1,
      Finset.prod_le_one₀ (fun i _ => (m.range i).1) (fun i _ => (m.range i).2)⟩
  exact ⟨le_rfl,zero_le_one⟩

lemma tap_one {X : Finset V} (h : X ⊆ m.core) : m.tap X = 1 := by
  rw [tap,ite_eq_left (h.trans m.sub)]
  exact Finset.prod_eq_one fun x hx => m.full _ (h hx)

lemma tap_sub {X : Finset V} (h : m.tap X ≠ 0) : X ⊆ m.kept := by
  have hs : X ⊆ m.Ω := by by_contra hn; simp [tap,hn] at h
  intro x hx
  refine Finset.mem_filter.mpr ⟨hs hx,fun hz => h ?_⟩
  rw [tap,ite_eq_left hs,Finset.prod_eq_zero hx hz]

lemma tap_insert {Y : Finset V} {x : V} (hy : x ∉ Y) (hx : x ∈ m.Ω) :
    m.tap (insert x Y) = m.tap Y * m.h x := by
  simp [tap,Finset.insert_subset_iff,hx,hy,ite_mul,mul_comm]

variable [Fintype V] (f : Finset V → ℂ)

def mass := ∑ X, (m.tap X)^2 * ‖f X‖^2
def apply (X : Finset V) : ℂ := (((Real.sqrt (m.mass f))⁻¹ * m.tap X : ℝ) : ℂ) * f X

lemma mass_le {sg : V → V → ℝ} (hf : Normal sg j f) : m.mass f ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun X _ => ?_) hf.unit.le
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (m.bounds X).1 (m.bounds X).2)

lemma supported {X : Finset V} (h : m.apply f X ≠ 0) : X ⊆ m.kept :=
  m.tap_sub fun he => h (by simp [apply,he])

lemma mass_identity (hm : 0 < m.mass f) (X : Finset V) :
    m.mass f * ‖m.apply f X‖^2 = (m.tap X)^2 * ‖f X‖^2 := by
  rw [apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,inv_pow,
    Real.sq_sqrt hm.le]
  field_simp

lemma normal {sg : V → V → ℝ} (hf : Normal sg j f) (hm : 0 < m.mass f) :
    Normal sg j (m.apply f) := by
  refine ⟨hf.sign,hf.anti,fun X hx => by simp [apply,hf.holes X hx],?_⟩
  apply mul_left_cancel₀ hm.ne'
  rw [Finset.mul_sum,mul_one]
  exact Finset.sum_congr rfl fun X _ => m.mass_identity f hm X

lemma wave_eq (sg : V → V → ℝ) (χ : V → Spinor) (hm : 0 < m.mass f)
    (Y : Finset V) (x : V) :
    Real.sqrt (m.mass f) • wave sg (m.apply f) χ m.kept Y x =
      m.tap Y • (m.h x • wave sg f χ m.Ω Y x) := by
  by_cases hx : x ∈ m.Ω
  · by_cases hh : m.h x = 0
    · simp [wave,kept,hx,hh]
    by_cases hy : x ∈ Y
    · simp [wave,kept,hx,hh,amp,hy]
    simp only [wave,kept,Finset.mem_filter,hx,hh,ne_eq,not_false_eq_true,true_and,
      ite_true,amp,ite_eq_right hy,apply,m.tap_insert hy hx,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_inv]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,smul_smul]
    congr 1
    have h0 : (Real.sqrt (m.mass f) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hm).ne'
    field_simp
  simp [wave,kept,hx]

end Mask

variable (u : Label d j s) (m : Mask (Sites d s))

def remain := (j:ℝ) - particleCount (u.kernel m.core)

lemma mass_lower : 1 - remain u m ≤ m.mass u.f := by
  classical
  have hc := u.norm.density (fun x => if x ∈ m.core then (1:ℝ) else 0)
  have hem : particleCount (u.kernel m.core) =
      ∑ X, (∑ x ∈ X, if x ∈ m.core then (1:ℝ) else 0) * ‖u.f X‖^2 := by
    rw [← hc]
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    exact Finset.sum_congr rfl fun x hx => trace_site _ _ u.unit hx
  rw [sub_le_comm,remain,hem]
  have hj : (j:ℝ) = ∑ X, (j:ℝ) * ‖u.f X‖^2 := by rw [← Finset.mul_sum,u.norm.unit,mul_one]
  conv_rhs => lhs; rw [hj]
  conv_lhs => lhs; rw [← u.norm.unit]
  rw [Mask.mass,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hx : X.card = j
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    by_cases h : X ⊆ m.core
    · rw [m.tap_one h,one_pow,one_mul,sub_self]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq hx)) (sq_nonneg _))
    have hl : (X.filter (· ∈ m.core)).card < j := by
      by_contra! hh
      exact h fun x hx' => (Finset.mem_filter.mp
        ((Finset.eq_of_subset_of_card_le (Finset.filter_subset _ X)
          (hx.trans_le hh)).symm ▸ hx' : x ∈ X.filter (· ∈ m.core))).2
    have hc : ((X.filter (· ∈ m.core)).card:ℝ) + 1 ≤ j := by exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u.f X‖),
      mul_nonneg (sq_nonneg (m.tap X)) (sq_nonneg ‖u.f X‖)]
  simp [u.norm.holes X hx]

def masked (hm : 0 < m.mass u.f) : Label d j s :=
  ⟨u.sg,m.apply u.f,u.χ,m.normal _ u.norm hm,u.unit⟩

lemma masked_full (hm : 0 < m.mass u.f) :
    particleCount ((masked u m hm).kernel m.kept) = j := by
  let v := masked u m hm
  apply sub_eq_zero.mp
  rw [Label.kernel,← neg_sub, v.norm.lost v.unit,neg_eq_zero]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [v.site]
  refine Finset.sum_eq_zero fun X _ => ?_
  by_cases h : v.f X = 0
  · simp [h]
  rw [ite_eq_right (show x ∉ X from fun h' => Finset.mem_compl.mp hx (m.supported u.f h h')),
    zero_mul]

end RoundDrop.Positions.Expanding
