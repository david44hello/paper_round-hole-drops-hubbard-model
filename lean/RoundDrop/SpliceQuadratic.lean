-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceHilbert

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open scoped Classical

def splitLine (P : Line) := ∀ v, ‖P v‖^2 + ‖v-P v‖^2 = ‖v‖^2

lemma split_zero : splitLine 0 := by intro v; simp

lemma split_unit {p : Direction} (hp : ‖p‖ = 1) : splitLine (line p) :=
  Pieces.pauli_contract p hp

lemma split_cost {P : Line} (hp : splitLine P) (A : Row Coeff) :
    costSq d P A = sq A - (1-alpha d) * sq (A - P.comp A) := by
  have he : sq (P.comp A) + sq (A - P.comp A) = sq A := by
    have hs := (row_sq standard (P.comp A)).add (row_sq standard (A - P.comp A))
    refine hs.unique ?_
    unfold splitLine at hp
    simp only [ContinuousLinearMap.comp_apply,sub_apply,hp]
    exact row_sq standard A
  unfold costSq
  linarith only [he]

lemma cost_le {P : Line} (hp : splitLine P) (A : Row Coeff) : costSq d P A ≤ sq A := by
  rw [split_cost hp]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (SpinFrame.alpha_le_one d)) (sq_pos _))

lemma cost_nn (d : Dim) (P : Line) (A : Row Coeff) : 0 ≤ costSq d P A :=
  add_nonneg (sq_pos _) (mul_nonneg (alpha_pos d).le (sq_pos _))

lemma cost_lower {P : Line} (hp : splitLine P) (A : Row Coeff) :
    alpha d * sq A ≤ costSq d P A := by
  have h₁ := split_cost (d := d) hp A
  unfold costSq at *
  have he : sq A = sq (P.comp A) + sq (A - P.comp A) := by linarith only [h₁]
  rw [he]
  linarith only [mul_nonneg (sub_nonneg.mpr (SpinFrame.alpha_le_one d))
    (sq_pos (P.comp A))]

lemma cost_zero_le {P : Line} (hp : splitLine P) (A : Row Coeff) :
    costSq d 0 A ≤ costSq d P A := by
  have he : costSq d 0 A = alpha d * sq A := by simp [costSq,sq]
  rw [he]
  exact cost_lower hp A

lemma young {t a b : ℝ} (ht : 0 < t) :
    (a+b)^2 ≤ (1+t)*a^2 + (1+1/t)*b^2 := by
  field_simp
  nlinarith only [sq_nonneg (t*a-b)]

lemma row_add (A B : Row Coeff) {t : ℝ} (ht : 0 < t) :
    sq (A+B) ≤ (1+t)*sq A + (1+1/t)*sq B := by
  refine hasSum_le ?_ (row_sq standard (A+B))
    (((row_sq standard A).mul_left (1+t)).add ((row_sq standard B).mul_left (1+1/t)))
  intro i
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (young ht)

def raw (F : Frame d Coeff) (x : Space d) := ∑ a, sq (F.D a x)
def priced (F : Frame d Coeff) (P : Line) (x : Space d) := ∑ a, costSq d P (F.D a x)

lemma raw_nn (F : Frame d Coeff) (x : Space d) : 0 ≤ raw F x :=
  Finset.sum_nonneg fun _ _ => sq_pos _

lemma priced_le {P : Line} (hp : splitLine P) (F : Frame d Coeff) (x : Space d) :
    priced F P x ≤ raw F x :=
  Finset.sum_le_sum fun _ _ => cost_le hp _

lemma priced_lower {P : Line} (hp : splitLine P) (F : Frame d Coeff) (x : Space d) :
    alpha d * raw F x ≤ priced F P x := by
  rw [raw,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => cost_lower hp _

lemma raw_modified (F : Frame d Coeff) {M : Space d → Line} {x : Space d}
    (hb : ‖M x‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    raw (F.modify M) x ≤ (1+t)*raw F x +
      (1+1/t) * SpinFrame.gradSq M x * F.rho x := by
  unfold raw SpinFrame.gradSq
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => (row_add _ _ ht).trans (add_le_add ?_ ?_)
  · have he := row_comp_le hb (F.D a x)
    rw [one_pow,one_mul] at he
    exact mul_le_mul_of_nonneg_left he (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (row_comp_le le_rfl _) (by positivity)

variable {u : Orbitals d}

lemma old_split (hu : u.IsState) :
    ∀ᵐ x ∂volume, splitLine (localLine u x) := by
  filter_upwards [hu.pythagoras] with x hx v
  rw [localLine_apply]
  exact hx v

lemma old_price (hu : u.IsState) :
    ∀ᵐ x ∂volume, priced (source hu u.spin) (localLine u x) x = u.kineticAt x := by
  refine source_kinetic hu _ _ ?_
  exact Eventually.of_forall fun x _ => localLine_apply _ x

lemma old_perp (hu : u.IsState) :
    ∀ᵐ x ∂volume, (∑ a, sq ((source hu u.spin).D a x -
      (localLine u x).comp ((source hu u.spin).D a x))) = u.D₂ x := by
  filter_upwards [ae_all_iff.mpr (fun a => ((old hu).grad a).single)] with x hx
  let F := source hu u.spin
  have h := hasSum_sum (s := Finset.univ)
    (fun a _ => row_sq standard (F.D a x - (localLine u x).comp (F.D a x)))
  refine h.tsum_eq.symm.trans (tsum_congr fun i => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : F.D a x (standard.vec i) = amp u i • u.grad i a x := hx a i
  rw [sub_apply,ContinuousLinearMap.comp_apply,he,map_smul,← smul_sub,amp_norm hu,localLine_apply]

lemma cut_perp (hu : u.IsState) (φ : Space d → ℝ) :
    ∀ᵐ x ∂volume, raw ((source hu u.spin).cut φ) x =
      priced ((source hu u.spin).cut φ) (localLine u x) x +
        (1-alpha d)*(φ x^2*u.D₂ x) := by
  have ha := source_range hu u.spin (localLine u) (Eventually.of_forall (localLine_apply u))
  filter_upwards [ha,old_perp hu,old_split hu] with x hx hd hp
  let F := source hu u.spin
  let P := localLine u x
  have he (a) : (F.cut φ).D a x - P.comp ((F.cut φ).D a x) =
      φ x • (F.D a x - P.comp (F.D a x)) := by
    apply ContinuousLinearMap.ext
    intro c
    have hc : P (F.A x c) = F.A x c := hx c
    have hl (r : ℝ) (v : Spinor) : P (r • v) = r • P v :=
      map_smul (P.restrictScalars ℝ) _ _
    simp only [Frame.cut,sub_apply,ContinuousLinearMap.comp_apply,smul_apply,add_apply,
      map_add,hl,hc,add_sub_add_right_eq_sub,smul_sub]
  change raw (F.cut φ) x = priced (F.cut φ) P x + _
  rw [← hd]
  unfold raw priced
  simp_rw [split_cost (P := P) hp,he,sq_smul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sub_add_cancel]

end RoundDrop.Splice
