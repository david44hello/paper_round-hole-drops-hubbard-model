-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityMagnet

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim}

def north : Direction := EuclideanSpace.single 0 1

lemma north_unit : ‖north‖ = 1 := by simp [north]

lemma ball_pos (d : Dim) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball (0 : Space d) r) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' measure_ball_ne_top

lemma defect_mono {u : Orbitals d} (h : u.IsState) {A B : Set (Space d)} (hab : A ⊆ B) :
    u.defect A ≤ u.defect B :=
  setIntegral_mono_set h.defects_integrable.1.integrableOn (ae_restrict_of_ae h.defects_integrable.2)
    (Eventually.of_forall hab)

lemma anchor {u : Orbitals d} (h : u.IsState) (x : Space d) {δ : ℝ} (hδ : 0 < δ)
    (hd : u.defect (Metric.ball x (1/2)) ≤ δ)
    (ho : volume (Metric.ball x (1/2) \ u.occupied) ≤ ENNReal.ofReal δ)
    (hb : 3*δ / volume.real (Metric.ball (0 : Space d) (1/2)) ≤ 1) :
    ∃ p : Direction, ‖p‖ = 1 ∧
      magnetMass u p x (1/2) ≤ 3*δ / volume.real (Metric.ball (0 : Space d) (1/2)) := by
  let B := Metric.ball x (1/2)
  let b := 3*δ / volume.real (Metric.ball (0 : Space d) (1/2))
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hm := h.occ.compl.mono (Measure.restrict_le_self (s := B))
  have hi : IntegrableOn (fun _ => (1:ℝ)) B volume := integrable_const _
  have hv : (∫ t in B, u.occupiedᶜ.indicator (fun _ => (1:ℝ)) t) ≤ δ := by
    rw [integral_indicator₀ hm,setIntegral_const,smul_eq_mul,mul_one,measureReal_restrict_apply₀ hm,
      Set.inter_comm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ho).trans_eq (ENNReal.toReal_ofReal hδ.le)
  by_contra! hn
  have hle : ∀ᵐ t ∂volume.restrict B, b ≤ u.D₃ t + u.occupiedᶜ.indicator (fun _ => (1:ℝ)) t := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,ae_restrict_of_ae h.unit]
      with t ht hu
    by_cases ht' : t ∈ u.occupied
    · rw [Set.indicator_of_notMem (show t ∉ u.occupiedᶜ from not_not.mpr ht'),add_zero]
      have hh : B ⊆ Metric.ball t 1 := by
        intro v hv'
        have h₁ := Metric.mem_ball.mp hv'
        have h₂ := Metric.mem_ball.mp ht
        rw [Metric.mem_ball]
        linarith [dist_triangle_right v t x]
      have hp : ‖u.magnet t‖ = 1 := by simp [magnet,ht',hu ht']
      exact ((hn _ hp).le.trans (magnet_mono h _ hh)).trans (unit_control h t)
    rw [Set.indicator_of_mem (show t ∈ u.occupiedᶜ from ht')]
    exact hb.trans (le_add_of_nonneg_left (d3_nonneg _ _))
  have hc := hi.indicator₀ hm
  have hle' := integral_mono_ae (integrable_const b)
    (h.translate_integrable.integrableOn.add hc) hle
  simp only [Pi.add_apply] at hle'
  rw [integral_add h.translate_integrable.integrableOn hc,setIntegral_const,smul_eq_mul] at hle'
  have he : volume.real B * b = 3*δ := by
    unfold B b
    rw [vol_ball_eq,mul_div_cancel₀ _ (ball_pos d (by norm_num : (0:ℝ) < 1/2)).ne']
  have hd' : (∫ t in B, u.D₃ t) ≤ δ := (d3_bound h x _).trans hd
  linarith only [hle',he,hv,hd',hδ]

variable {u : ℕ → Orbitals d} {x : ℕ → Space d} {p : ℕ → Direction}

/-- Iteration on overlapping balls avoids any assumed Poincaré inequality
for the nonlocal defect. -/
lemma spread (h : ∀ n, (u n).IsState) (hd : Clean u x)
    (hp : Tendsto (fun n => magnetMass (u n) (p n) (x n) (1/2)) atTop (𝓝 0)) :
    Aligned u x p := by
  have induct (k : ℕ) : Tendsto (fun n => magnetMass (u n) (p n) (x n) ((k+1:ℝ)/2))
      atTop (𝓝 0) := by
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      let r := ((k:ℝ)+1)/2
      have hr : 1/2 ≤ r := by unfold r; linarith [(Nat.cast_nonneg (α := ℝ) k)]
      let V := volume.real (Metric.ball (0 : Space d) (1/4))
      have hv : 0 < V := ball_pos _ (by norm_num)
      have he : ((↑(k+1 : ℕ) : ℝ)+1)/2 = r+1/2 := by push_cast; unfold r; ring
      simp_rw [he]
      refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
        (fun n => (le_div_iff₀' hv).mpr (propagate (h n) (p n) (x n) hr)) ?_
      simpa only [mul_zero,add_zero,zero_div] using
        (((hd (r+1/2) (by linarith)).const_mul 2).add
          ((ih.const_mul 2).const_mul (volume.real (Metric.ball (0 : Space d) (r+1/2))))).div_const V
  intro r _
  obtain ⟨k,hk⟩ := exists_nat_gt (2*r)
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n =>
    magnet_mono (h n) (p n) (Metric.ball_subset_ball (by linarith : r ≤ ((k:ℝ)+1)/2))) (induct k)

def stepSize (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

lemma inv_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

lemma inv_zero : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n : ℕ => (le_add_of_nonneg_right
    zero_le_one : (n : ℝ) ≤ (n:ℝ)+1)) tendsto_natCast_atTop_atTop)

lemma clean_of_bound (h : ∀ n, (u n).IsState)
    (hb : ∀ n, (u n).defect (Metric.ball (x n) (n+1)) ≤ stepSize n) : Clean u x := by
  intro r _
  refine squeeze_zero' (Eventually.of_forall fun n =>
    integral_nonneg_of_ae (ae_restrict_of_ae (h n).defects_integrable.2)) ?_ inv_zero
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with n hn
  exact (defect_mono (h n) (Metric.ball_subset_ball (by linarith : r ≤ (n:ℝ)+1))).trans (hb n)

theorem full_alignment (h : ∀ n, (u n).IsState)
    (hb : ∀ n, (u n).defect (Metric.ball (x n) (n+1)) ≤ stepSize n)
    (ho : ∀ n, volume (Metric.ball (x n) (n+1) \ (u n).occupied) ≤ ENNReal.ofReal (stepSize n)) :
    ∃ p, (∀ n, ‖p n‖ = 1) ∧ Aligned u x p := by
  let b := fun n => 3 * stepSize n / volume.real (Metric.ball (0 : Space d) (1/2))
  have ht : Tendsto b atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using ((inv_zero.const_mul 3).div_const
      (volume.real (Metric.ball (0 : Space d) (1/2))))
  have he (n : ℕ) : ∃ p : Direction, ‖p‖ = 1 ∧
      (b n ≤ 1 → magnetMass (u n) p (x n) (1/2) ≤ b n) := by
    by_cases hn : b n ≤ 1
    · have hs : Metric.ball (x n) (1/2) ⊆ Metric.ball (x n) (n+1) :=
        Metric.ball_subset_ball (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨q,hq,hq'⟩ := anchor (h n) (x n) (inv_pos n)
        ((defect_mono (h n) hs).trans (hb n))
        ((measure_mono (Set.sdiff_subset_sdiff_left hs)).trans (ho n)) hn
      exact ⟨q,hq,fun _ => hq'⟩
    exact ⟨north,north_unit,fun h => (hn h).elim⟩
  choose q hq hq' using he
  refine ⟨q,hq,spread h (clean_of_bound h hb) ?_⟩
  exact squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _)
    ((ht.eventually_lt_const zero_lt_one).mono fun n hn => hq' n hn.le) ht

theorem empty_alignment (h : ∀ n, (u n).IsState)
    (ho : ∀ n, volume (Metric.ball (x n) (n+1) ∩ (u n).occupied) ≤ ENNReal.ofReal (stepSize n)) :
    Aligned u x (fun _ => 0) := by
  intro r _
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => sq_nonneg _) ?_ inv_zero
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with n hn
  have he : err (u n) 0 =ᵐ[volume] (u n).occupied.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [(h n).unit] with y hy
    by_cases hm : y ∈ (u n).occupied <;> simp [err,magnet,hm,hy]
  have hm := (h n).occ.mono (Measure.restrict_le_self (s := Metric.ball (x n) r))
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_indicator₀ hm,setIntegral_const,
    smul_eq_mul,mul_one,measureReal_restrict_apply₀ hm,Set.inter_comm]
  have hs := Metric.ball_subset_ball (x := x n) (by linarith : r ≤ (n:ℝ)+1)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono
    (Set.inter_subset_inter_left _ hs)).trans (ho n))).trans_eq (ENNReal.toReal_ofReal (inv_pos n).le)

end Rigidity
end RoundDrop
