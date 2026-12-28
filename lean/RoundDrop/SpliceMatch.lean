-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceDirection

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

open SpinFrame

variable {m : Space d → Direction} {M : Space d → Line} {r : Space d → Spinor}
  {a ψ : Space d → ℝ} {p : Direction} {B C R T V : ℝ}

lemma chosen_old (hw : 1 ≤ w) (hu : u.IsState)
    (hM : MaskData Q u m w B M) (hr : TurnData Q u m p w C R r)
    (ha : ScalarData θ Q e u m w T V a ψ) :
    ∀ᵐ x ∂volume, Q.cut θ w x ≠ 0 → ∀ v,
      line (common p (ψ x) (a x • r x) (M x) (u.magnet x)) (M x (u.P x v)) = M x (u.P x v) := by
  filter_upwards [hu.unit] with x hx hn v
  have hw' : w < Q.depth x := lt_of_not_ge (fun h => hn (cut_zero θ hw h))
  have hψ := ha.inner x (by linarith)
  rw [common,ite_eq_right (not_not.mpr hψ)]
  by_cases hb : a x • r x = 0
  · rw [ite_eq_right (not_not.mpr hb)]
    exact common_old u p hx _ _
  have hax : a x ≠ 0 := fun he => hb (by simp [he])
  have hmx := ha.active x (by linarith) hax
  have hmx' : m x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : ‖direction (m x)‖ = 1 := by
    rw [direction,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hmx')]
  have he : line (direction (m x)) (a x • r x) = a x • r x := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,hr.aligned x hw' hmx]
  have ht : Q.depth x < 2*w := by
    by_contra! ht
    have hh := ha.budget x
    rw [cut_one θ hw ht] at hh
    exact hax (by nlinarith [sq_nonneg (ψ x)])
  rw [ite_eq_left hb,choose_unique hd p hb he]
  exact hM.aligned x hw' ht hmx _

lemma chosen_sea (hw : 1 ≤ w) (hp : ‖p‖ = 1)
    (hr : TurnData Q u m p w C R r) (ha : ScalarData θ Q e u m w T V a ψ)
    (M : Space d → Line) (x : Space d) :
    line (common p (ψ x) (a x • r x) (M x) (u.magnet x)) (a x • r x) = a x • r x := by
  by_cases hb : a x • r x = 0
  · rw [hb,map_zero]
  by_cases hψ : ψ x ≠ 0
  · have h : Q.depth x ≤ 0 := by
      by_contra! h
      exact hψ (ha.inner x (by linarith))
    rw [common,ite_eq_left hψ,hr.outside x h,RCLike.real_smul_eq_coe_smul (K := ℂ),
      map_smul,show line p (baseSpinor p) = baseSpinor p from baseSpinor_fix hp]
  rw [common,ite_eq_right hψ,ite_eq_left hb,choose_fixes]

theorem match_plan (d : Dim) : Match d := by
  intro θ Q e u w p m M r a ψ B C R T V hw hu hp hM hr ha
  have hl := product_lip ha.lipA hr.lip ha.rangeA hr.bound
  let P : Plan θ Q e u w := {
    M := M
    b := fun x => a x • r x
    ψ := ψ
    p := p
    n := fun x => common p (ψ x) (a x • r x) (M x) (u.magnet x)
    lipM := hM.lip
    lipB := hl
    lip := ha.lip
    compact := ha.compact.smul_right
    contraction := hM.contraction
    range := ha.range
    budget := fun x => by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      exact (add_le_add (add_le_add le_rfl
        (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hr.bound x))))
        le_rfl).trans (ha.budget x)
    unit := hp
    measurable := common_meas hu p ha.lip.choose_spec.continuous hl.choose_spec.continuous
      hM.lip.choose_spec.continuous
    normalized := Eventually.of_forall fun _ => common_norm hp _ _ _ _
    oldLine := chosen_old hw hu hM hr ha
    seaLine := Eventually.of_forall (chosen_sea hw hp hr ha M)
    same := Eventually.of_forall fun _ h => by rw [common,ite_eq_left h]
    keep := hM.keep
    outer := fun x hx => by rw [ha.outer x hx,zero_smul]
    inner := ha.inner
    tail := ha.tail }
  exact ⟨P,rfl,rfl,rfl,rfl⟩

end RoundDrop.Splice
