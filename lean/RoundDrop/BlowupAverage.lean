-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupMismatch

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

def start (s δ L : ℝ) := (1-2*δ)*s*L
def stop (s δ L : ℝ) := (1-δ)*s*L
def radii (s δ L : ℝ) := Set.Ioo (start s δ L) (stop s δ L)

lemma radii_volume {s δ L : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hL : 0 < L) :
    volume.real (radii s δ L) = δ*s*L := by
  have h : stop s δ L - start s δ L = δ*s*L := by unfold start stop; ring
  exact (Real.volume_real_Ioo_of_le (sub_nonneg.mp (h.symm ▸ (by positivity : 0 ≤ δ*s*L)))).trans h

/-- Radius integration of the two penalties, including cancellation
of the factor 1/w against the overlap length 4w. -/
private lemma integrate_prices {l u G A w r B C : ℝ} (Q : Window d) (hw : 0 < w)
    (hr : 0 < r) (hB : 0 < B) (hC : 0 < C)
    {g h : Space d → ℝ} (gi : Integrable g volume) (gp : 0 ≤ᵐ[volume] g)
    (hi : Integrable h volume) (hp : 0 ≤ᵐ[volume] h)
    {f : ℝ → ℝ} (fi : IntegrableOn f (Set.Ioo l u) volume)
    (hf : ∀ t ∈ Set.Ioo l u, G ≤ f t + C * (A +
      shell Q 0 (4*w) g t / w + B * shell Q (-2*r) (4*w+2*r) h t)) :
    volume.real (Set.Ioo l u) * G ≤ (∫ t in Set.Ioo l u, f t) +
      C * (volume.real (Set.Ioo l u)*A + 4 * (∫ x, g x) +
        B * ((4*w+4*r) * ∫ x, h x)) := by
  obtain ⟨g₁,g₂⟩ := shell_average Q l u (by positivity : 0 ≤ 4*w) gi gp
  obtain ⟨h₁,h₂⟩ := shell_average Q l u (by linarith : -2*r ≤ 4*w+2*r) hi hp
  have hm : volume (Set.Ioo l u) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hA := integrableOn_const (C := A) hm
  have h₃ := Integrable.div_const g₁ w
  have h₄ := Integrable.const_mul h₁ B
  have hu := setIntegral_mono_on (integrableOn_const (C := G) hm)
    (fi.add (Integrable.const_mul ((hA.add h₃).add h₄) C)) measurableSet_Ioo hf
  rw [setIntegral_const, smul_eq_mul, integral_add' fi
    (Integrable.const_mul ((hA.add h₃).add h₄) C), integral_const_mul] at hu
  simp only [Pi.add_apply] at hu
  have hsum : IntegrableOn (fun t => A + shell Q 0 (4*w) g t / w) (Set.Ioo l u) volume :=
    hA.add h₃
  rw [integral_add hsum h₄, integral_add hA h₃, integral_const_mul, integral_div,
    setIntegral_const, smul_eq_mul] at hu
  apply hu.trans
  simp only [sub_zero] at g₂
  rw [show 4*w+2*r - -2*r = 4*w+4*r by ring] at h₂
  have hg : (∫ t in Set.Ioo l u, shell Q 0 (4*w) g t) / w ≤ 4 * ∫ x, g x := by
    rw [div_le_iff₀ hw]
    exact g₂.trans_eq (by ring)
  gcongr

def sampled (v : Orbitals d) (θ : RoundDrop.Cutoff) (Q : Window d) (w t : ℝ) :=
  v.cutoffEnergy ((resize Q t).cut θ w)

lemma expected_floor (hσ : 0 ≤ sigma d) (Q : Window d) (e : Exterior)
    {j : ℕ} (hj : 1 ≤ j) {s δ t : ℝ} (hs : 0 < s) (hd : δ ≤ 1/8)
    (ht : t ∈ radii s δ (stretch d j)) :
    gain d e 0 δ s * surfaceScale d j ≤ (resize Q t).expected e := by
  unfold gain Window.expected
  split
  · simp only [faceRate, zero_mul, sub_zero, resize]
    rw [← stretch_power, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hσ
    apply pow_le_pow_left₀
    · have h := stretch_pos d hj
      have : 0 ≤ 1-2*δ := by linarith
      positivity
    · have ht' : (1-2*δ)*s*stretch d j < t := ht.1
      linarith
  · simp

private lemma normalize_prices {L S w δ s G A T C B r V M : ℝ}
    (hL : 0 < L) (hS : 0 < S) (hw : 0 < w) (hd : 0 < δ) (hs : 0 < s)
    (h : δ*s*L*(G*S) ≤ δ*s*L*(T*S) +
      C*(δ*s*L*(A*S/w) + 4*(L*S*V) + B*((4*w+4*r)*(M*S)))) :
    G ≤ T + C*(A/w + 4/(δ*s)*V + (B*(4*w+4*r)*M/(δ*s))/L) := by
  apply le_of_mul_le_mul_left _ (show 0 < δ*s*L*S by positivity)
  calc
    _ = δ*s*L*(G*S) := by ring
    _ ≤ _ := h
    _ = _ := by field_simp


/-- One application of the physical cell inequality averaged over radii.
The last error vanishes at fixed w,B,r. The phase term has no w left. -/
theorem radius_average (hσ : 0 ≤ sigma d) (p : LimitData d)
    (Q : Window d) (e : Exterior) (θ : RoundDrop.Cutoff) {j : ℕ} {F : Tuple d j}
    {w δ C B r M T : ℝ} {b y : Space d}
    (hj : 1 ≤ j) (hw : 0 < w) (hs : 0 < Q.s) (hδ : 0 < δ) (hd : δ ≤ 1/8)
    (hC : 0 < C) (hB : 0 < B) (hr : 0 < r)
    (hy : SmallShift Q δ y) (hP : volume (symmDiff (scaledPhase F b) p.E) ≠ ⊤)
    (hi : Integrable (pureState F).defects volume) (hp : 0 ≤ᵐ[volume] (pureState F).defects)
    (hM : (pureState F).defect Set.univ ≤ M * surfaceScale d j)
    (cell : ∀ t ∈ radii Q.s δ (stretch d j),
      let L := resize (moved Q j b y) t
      L.expected e - C * L.fee e (pureState F) w B r ≤ (pureState F).cutoffEnergy (L.cut θ w))
    (fi : IntegrableOn (sampled (pureState F) θ (moved Q j b y) w)
      (radii Q.s δ (stretch d j)) volume)
    (hu : (∫ t in radii Q.s δ (stretch d j), sampled (pureState F) θ (moved Q j b y) w t) ≤
      δ*Q.s*stretch d j * (T * surfaceScale d j)) :
    gain d e 0 δ Q.s ≤ T + C * (Q.s^(d.toNat-1)/w +
      4/(δ*Q.s) * (volume.real (symmDiff (scaledPhase F b) p.E) + errorVol p Q e +
        drift d e δ Q.s) + (B*(4*w+4*r)*M/(δ*Q.s))/stretch d j) := by
  obtain ⟨g,gi,gp,gV,hg⟩ := discrepancy_envelope p e hj hs hδ hd hy w hP
  let P := moved Q j b y
  let S := surfaceScale d j
  have hL := stretch_pos d hj
  have hS := scale_pos d hj
  have ha : ∀ t ∈ radii Q.s δ (stretch d j), gain d e 0 δ Q.s * surfaceScale d j ≤
      sampled (pureState F) θ P w t +
      C * (Q.s^(d.toNat-1)*S/w + shell P 0 (4*w) g t / w +
        B * shell P (-2*r) (4*w+2*r) (pureState F).defects t) := by
    intro t ht
    have hex := expected_floor hσ P e hj hs hd ht
    apply hex.trans
    apply (sub_le_iff_le_add.mp (cell t ht)).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hC.le
    unfold Window.fee
    refine add_le_add (add_le_add ?_ ?_) ?_
    · apply div_le_div_of_nonneg_right _ hw.le
      change t^(d.toNat-1) ≤ Q.s^(d.toNat-1)*surfaceScale d j
      rw [← stretch_power, ← mul_pow]
      have hl : (1-2*δ)*Q.s*stretch d j < t := ht.1
      have hh : t < (1-δ)*Q.s*stretch d j := ht.2
      have hbase : 0 < 1-2*δ := by linarith
      have ht0 : 0 ≤ t := (show 0 < (1-2*δ)*Q.s*stretch d j by positivity).le.trans hl.le
      apply pow_le_pow_left₀ ht0
      linarith [mul_pos (mul_pos hδ hs) hL]
    · exact div_le_div_of_nonneg_right (hg t ht.2) hw.le
    · exact mul_le_mul_of_nonneg_left (thick_fee P _ w t hr hi hp) hB.le
  have h := integrate_prices P hw hr hB hC gi gp hi hp fi ha
  change volume.real (radii Q.s δ (stretch d j)) * _ ≤ _ +
    C * (volume.real (radii Q.s δ (stretch d j))*_ + _ + _) at h
  rw [radii_volume hs hδ hL] at h
  rw [Orbitals.defect, setIntegral_univ] at hM
  apply normalize_prices hL hS hw hδ hs
  exact h.trans (add_le_add hu (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left gV (by norm_num)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by positivity)) hB.le)) hC.le))

end RoundDrop.Blowup
