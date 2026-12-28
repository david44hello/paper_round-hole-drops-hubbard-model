-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceGates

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

open SpinFrame (gradSq gradSq_nonneg)
variable {m : Space d → Direction} {M : Space d → Line} {r : Space d → Spinor}
  {a ψ J : Space d → ℝ} {p : Direction} {B C R T V D : ℝ}

lemma d3_nn (u : Orbitals d) (x : Space d) : 0 ≤ u.D₃ x :=
  integral_nonneg fun _ => sq_nonneg _

lemma load_pos (w : ℝ) (hD : 0 < D) (hB : 0 < B) (hR : 0 < R) (hV : 0 < V) :
    0 < loadFactor w D B R V := by unfold loadFactor; positivity

lemma cap_pos (hC : 0 < C) (hT : 0 < T) : 0 < capFactor C T := by
  unfold capFactor
  positivity

/-- The three bounds on D₃ are used at different steps of the
construction, and only their sum needs to enter the shell estimate. -/
lemma split_payment (hD : 0 < D) (hB : 0 < B) (hR : 0 < R) (hV : 0 < V)
    (hu : u.IsState) {x : Space d} {j : ℝ}
    (h : loadFactor w D B R V * (u.D₂ x + u.D₃ x) ≤ j)
    (hm : ‖m x-u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ D * u.D₃ x) :
    u.D₂ x ≤ j ∧ B*u.D₃ x ≤ j ∧ R*u.D₃ x ≤ j ∧ V*u.D₃ x ≤ j ∧
      (4+w^2)*‖m x-u.magnet x‖^2 ≤ j := by
  have h₂ := normal_nn hu x
  have h₃ := d3_nn u x
  have hp := load_pos w hD hB hR hV
  have hi := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₂) hp.le).trans h
  have hh := mul_pos (by positivity : 0 < 4+w^2) hD
  have h₁ : 1 ≤ loadFactor w D B R V := by unfold loadFactor; linarith
  refine ⟨(le_mul_of_one_le_left h₂ h₁).trans
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₃) hp.le).trans h),?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (show B ≤ loadFactor w D B R V by
      unfold loadFactor; linarith) h₃).trans hi
  · exact (mul_le_mul_of_nonneg_right (show R ≤ loadFactor w D B R V by
      unfold loadFactor; linarith) h₃).trans hi
  · exact (mul_le_mul_of_nonneg_right (show V ≤ loadFactor w D B R V by
      unfold loadFactor; linarith) h₃).trans hi
  refine (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sq_nonneg _)).trans hm) (by positivity : 0 ≤ 4+w^2)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (show (4+w^2)*D ≤ loadFactor w D B R V by
    unfold loadFactor; linarith) h₃).trans hi

lemma bills (P : Plan θ Q e u w)
    (hw : 1 ≤ w) (hu : u.IsState) (hD : 0 < D) (hB : 0 < B) (hR : 0 < R)
    (hV : 0 < V) (hC : 0 < C) (hT : 0 < T) (hp : ‖p‖ = 1)
    (hm : Smoothed u m D) (hM : MaskData Q u m w B M)
    (hr : TurnData Q u m p w C R r) (ha : ScalarData θ Q e u m w T V a ψ)
    (hpay : Pays Q e u w (loadFactor w D B R V) m p J)
    (h₁ : P.M = M) (h₂ : P.b = (fun x => a x • r x)) (h₃ : P.ψ = ψ) :
    ∀ᵐ x ∂volume, x ∈ Q.inside w → LocalBill P (capFactor C T) x (J x) := by
  filter_upwards [hpay.nonneg,hpay.base,hpay.kinetic,hpay.defects,hpay.cap,
    hm.2.2,hM.loss,hM.speed,hr.speed,ha.speed,ha.cover,
    ha.lipA.choose_spec.ae_differentiableAt,hr.lip.choose_spec.ae_differentiableAt,hu.unit]
    with x hnn h₀ hk hd hcap hsm hl hspeed hturn hs hv hda hdr hunit hx
  have hj := hnn hx
  have hbase := h₀ hx
  have harea (ht : x ∈ turnZone Q w) := (base_shell (turn_shell hw ht)).trans hbase
  have hbuf (hb : x ∈ buffer Q w) := split_payment hD hB hR hV hu (hd hb) hsm
  have hi : V * (buffer Q w).indicator u.D₃ x ≤ J x := by
    by_cases hb : x ∈ buffer Q w
    · rw [Set.indicator_of_mem hb]
      exact (hbuf hb).2.2.2.1
    rw [Set.indicator_of_notMem hb,mul_zero]
    exact hj
  have hfund : T * basic Q e u w x + V * (buffer Q w).indicator u.D₃ x ≤ (T+1)*J x := by
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hbase hT.le) hi
  refine ⟨hj,harea,hk,fun ht => (hbuf (turn_buffer hw ht)).1,?_,?_,?_,?_⟩
  · intro ht v hfix
    rw [h₁]
    refine (hl ht v hfix).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
      (sq_nonneg _)))
    linarith only [harea ht,(hbuf (turn_buffer hw ht)).2.1]
  · intro ht
    rw [h₁]
    exact (hspeed ht).trans (hbuf (turn_buffer hw ht)).2.1
  · rw [h₂,h₃,capFactor]
    have hgrad := product_gradient hda hdr (hr.bound x)
    have hA := (hs hx).trans hfund
    have hR' := turn_derivative hw hC hr ha hj hbase (fun hb => (hbuf hb).2.2.1) hturn
    linarith only [hgrad,hA,hR',sq_nonneg ‖fderiv ℝ ψ x‖]
  intro hactive
  rw [h₂,h₃] at hactive ⊢
  have ha' : (Q.cut θ w x ≠ 0 ∧ x ∈ u.occupied) ∨ a x ≠ 0 ∨ ψ x ≠ 0 := by
    rcases hactive with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (fun he => h (by simp [he])))
    exact Or.inr (Or.inr h)
  have hvol := (hv hx ha').trans hfund
  have hnorm := turn_loss hw hp hr ha hj hcap (fun hb => (hbuf hb).2.2.2.2) hunit
  unfold capFactor
  linarith only [hvol,hnorm,mul_nonneg hT.le hj,mul_nonneg hC.le hj,hj]

end RoundDrop.Splice
