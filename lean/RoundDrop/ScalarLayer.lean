-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ScalarLayerSpeed

/-!
# Scalar envelopes for the joining lemma

The same blend multiplies both gates. It cuts off the smoothed
magnetization inside the window and interpolates to the exterior profile
over a width of `min 1 (w/3)`. The gate identity gives the exact sum of
squares. At points of small charge, `blend_flat` makes this blend locally
zero or one, giving exact coverage on the active set. The same dichotomy
controls its derivative in `blend_slope`.
-/

@[expose] public section
noncomputable section
namespace RoundDrop.Splice.ScalarLayer

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Classical

variable {d : Dim} {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d}
  {m : Space d → Direction} {w D : ℝ} {x : Space d}

lemma amp_sum (θ : Cutoff) (Q : Window d) (e : Exterior) (hw : 1 ≤ w)
    (m : Space d → Direction) (x : Space d) :
    compactAmp θ Q e w m x ^ 2 + exteriorAmp θ Q e w m x ^ 2 =
      (1 - Q.cut θ w x ^ 2) * blend Q e w m x ^ 2 := by
  rw [compactAmp,exteriorAmp,mul_pow,mul_pow,← add_mul,gate_sum θ hw]

lemma budget (θ : Cutoff) (Q : Window d) (e : Exterior) (hw : 1 ≤ w)
    (m : Space d → Direction) (x : Space d) :
    Q.cut θ w x ^ 2 + compactAmp θ Q e w m x ^ 2 + exteriorAmp θ Q e w m x ^ 2 ≤ 1 := by
  rw [add_assoc,amp_sum θ Q e hw]
  have hc := cut_range θ Q w x
  have hb := blend_range Q e w m x
  have hn : 0 ≤ 1 - Q.cut θ w x ^ 2 := sub_nonneg.mpr (pow_le_one₀ hc.1 hc.2)
  exact (add_le_add le_rfl (mul_le_of_le_one_right hn (pow_le_one₀ hb.1 hb.2))).trans
    (add_sub_cancel _ _).le

lemma outer (θ : Cutoff) (e : Exterior) (m : Space d → Direction) (hw : 1 ≤ w)
    (h : Q.depth x ≤ -w) : compactAmp θ Q e w m x = 0 := by
  rw [compactAmp,(gate_outer θ hw h).1,zero_mul]

lemma inner (θ : Cutoff) (e : Exterior) (m : Space d → Direction) (hw : 1 ≤ w)
    (h : -w/2 ≤ Q.depth x) : exteriorAmp θ Q e w m x = 0 := by
  rw [exteriorAmp,gate_inner θ hw h,zero_mul]

lemma exterior_tail (θ : Cutoff) (e : Exterior) (m : Space d → Direction) (hw : 1 ≤ w)
    (h : Q.depth x ≤ -w) : exteriorAmp θ Q e w m x = Q.tail e x := by
  have ht : width w ≤ w := (min_le_left _ _).trans hw
  rw [exteriorAmp,(gate_outer θ hw h).2,one_mul,blend_out e m hw (h.trans (neg_le_neg ht))]

lemma active (hw : 1 ≤ w) (h : 0 < Q.depth x) (ha : compactAmp θ Q e w m x ≠ 0) :
    1/2 < ‖m x‖ := by
  by_contra! hn
  apply ha
  rw [compactAmp,blend_in e m hw h.le,select_zero hn,mul_zero]

/-- With small local charge, every point where a state is present is
fully covered by the squared amplitudes. -/
lemma covered (hD : 0 < D) (hw : 1 ≤ w) (hi : x ∈ Q.inside w)
    (hm : Continuous m) (hu : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (hs : ‖m x - u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ D * u.D₃ x)
    (ha : (Q.cut θ w x ≠ 0 ∧ x ∈ u.occupied) ∨
      compactAmp θ Q e w m x ≠ 0 ∨ exteriorAmp θ Q e w m x ≠ 0)
    (hc : 16 * charge Q e u w D x < 1) :
    Q.cut θ w x ^ 2 * flag u.occupied x +
      compactAmp θ Q e w m x ^ 2 + exteriorAmp θ Q e w m x ^ 2 = 1 := by
  rcases le_or_gt (Q.depth x) (3*w) with h|h
  · obtain ⟨c,hflat,hc',hmatch⟩ := blend_flat hD hw hi h hc hm hu hs
    have he : blend Q e w m x = c := hflat.eq_of_nhds
    have hone : c = 1 := by
      rcases hc' with hzero|hone
      · exfalso
        rcases ha with ⟨hcut,ho⟩|ha|hp
        · have hd : 0 < Q.depth x :=
            lt_of_not_ge fun hd => hcut (cut_zero θ hw (by linarith))
          have hh := hmatch hd
          rw [flag_yes ho,hzero] at hh
          exact zero_ne_one hh
        · exact ha (by rw [compactAmp,he,hzero,mul_zero])
        exact hp (by rw [exteriorAmp,he,hzero,mul_zero])
      exact hone
    have hh : Q.cut θ w x ^ 2 * flag u.occupied x = Q.cut θ w x ^ 2 := by
      rcases le_or_gt (Q.depth x) 0 with hd|hd
      · rw [cut_zero θ hw (show Q.depth x ≤ w by linarith)]
        ring
      rw [← hmatch hd,hone,mul_one]
    rw [hh,add_assoc,amp_sum θ Q e hw,he,hone]
    ring
  have h' : 2*w ≤ Q.depth x := by linarith
  have hzero := gate_deep θ hw h'
  have ho : x ∈ u.occupied := by
    rcases ha with h|ha|hp
    · exact h.2
    · exact False.elim (ha (by rw [compactAmp,hzero.1,zero_mul]))
    exact False.elim (hp (by rw [exteriorAmp,hzero.2,zero_mul]))
  rw [flag_yes ho,add_assoc,amp_sum θ Q e hw,cut_one θ hw h']
  ring

lemma cover (L : ℝ) (hD : 0 < D) (hw : 1 ≤ w) (hi : x ∈ Q.inside w)
    (hm : Continuous m) (hu : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (hs : ‖m x - u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ D * u.D₃ x)
    (ha : (Q.cut θ w x ≠ 0 ∧ x ∈ u.occupied) ∨
      compactAmp θ Q e w m x ≠ 0 ∨ exteriorAmp θ Q e w m x ≠ 0) :
    1 - Q.cut θ w x ^ 2 * flag u.occupied x -
      compactAmp θ Q e w m x ^ 2 - exteriorAmp θ Q e w m x ^ 2 ≤
      coefficient d L * charge Q e u w D x := by
  have hn := charge_pos (Q := Q) (e := e) (u := u) (w := w) (x := x) hD
  rcases lt_or_ge (16 * charge Q e u w D x) 1 with h|h
  · linarith only [covered hD hw hi hm hu hs ha h,mul_nonneg (coefficient_pos d L).le hn]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (coefficient_lower d L) hn))
  exact (sub_le_self _ (sq_nonneg _)).trans ((sub_le_self _ (sq_nonneg _)).trans
    (sub_le_self _ (mul_nonneg (sq_nonneg _) (flag_nonneg _ _))))

theorem data {L : ℝ} (hL : 0 < L) (hD : 0 < D) (hw : 1 ≤ w)
    (ha : Moves (gate θ Q w) (L/w)) (hp : Moves (outGate θ Q w) (L/w))
    (e : Exterior) (hu : u.IsState) (hm : Smoothed u m D) :
    ScalarData θ Q e u m w (coefficient d L) (coefficient d L * D)
      (compactAmp θ Q e w m) (exteriorAmp θ Q e w m) := by
  obtain ⟨⟨K,hK⟩,_,hs⟩ := hm
  have hb := blend_moves Q e hw hK
  have hr := blend_range Q e w m
  have hra := gate_range θ Q w
  have hrp := out_range θ Q w
  have hw' : 0 < w := by linarith
  have hl : 0 ≤ L/w + (7 + 4*(K:ℝ)) := by positivity
  refine ⟨⟨_,(ha.mul hb hra hr).lip hl⟩,⟨_,(hp.mul hb hrp hr).lip hl⟩,
    compact_of_outer (Q := Q) (w := w) (fun _ => outer θ e m hw),
    fun y => mul_range (hra y) (hr y),fun y => mul_range (hrp y) (hr y),
    budget θ Q e hw m,fun _ => outer θ e m hw,fun _ => inner θ e m hw,
    fun _ => exterior_tail θ e m hw,fun _ => active hw,?_,?_⟩
  · filter_upwards [hu.unit,hs,hK.ae_differentiableAt] with y hy he hd hi
    have h := speed (e := e) hD hw hL ha hp hi hK.continuous hd hy he
    rw [charge,mul_add,← mul_assoc _ D] at h
    exact h
  filter_upwards [hu.unit,hs] with y hy he hi hactive
  have h := cover L hD hw hi hK.continuous hy he hactive
  rw [charge,mul_add,← mul_assoc _ D] at h
  exact h

end RoundDrop.Splice.ScalarLayer

namespace RoundDrop.Splice

open HubbardCoexistence

/-- Scalar envelopes for the joining lemma. The defect coefficient can
even be chosen independently of the width and the size of the window. -/
theorem amplitudes (d : Dim) : Amplitudes d := by
  intro θ D hD
  obtain ⟨L,hL,hg⟩ := ScalarLayer.gate_moves (d := d) θ
  have hc := ScalarLayer.coefficient_pos d L
  refine ⟨_,hc,fun w hw => ⟨_,mul_pos hc hD,fun Q e u m _ hu hm => ?_⟩⟩
  obtain ⟨ha,hp⟩ := hg w hw Q
  exact ⟨_,_,ScalarLayer.data hL hD hw ha hp e hu hm⟩

end RoundDrop.Splice
