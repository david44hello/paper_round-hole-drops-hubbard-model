-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityChannels
public import RoundDrop.RigidityDiagonal

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals

variable {d : Dim} {u : ℕ → Orbitals d} {x : ℕ → Space d} {p : ℕ → Direction}

/-- The large-momentum remainder needed for one mode, in localized
Hilbert-Schmidt norm. -/
def Truncated (h : ∀ n, (u n).IsState) (x : ℕ → Space d) (p : ℕ → Direction) (a : Mode d) :=
  Small x (fun n e => amplitude (h n) a e - response (h n) (both (p n) (cut a) e))

lemma opposite_small (h : ∀ n, (u n).IsState) (hd : Clean u x) (ha : Aligned u x p)
    (hp : ∀ n, ‖p n‖ ≤ 1) {z : ℕ → Spinor} (hz : ∀ n, ‖z n‖ = 1)
    (hfix : ∀ n, p n = 0 ∨ pauliProject (p n) (z n) = 0) (a : Mode d) :
    Small x (fun n e => response (h n) (packet (z n) (cut a) e)) := by
  apply Quiet.small _ hz
  refine Quiet.band hz (fun n => response_bound (h n)) ?_ (cut_supported a)
  apply quiet_low _ hz h hd ha hp
  intro n
  filter_upwards [(h n).defects_integrable.2] with y hy
  have ht := response_le (h n) (hp n) (hz n) (hfix n) y
  linarith only [ht,hy,sq_nonneg ‖response (h n) (row (z n) y (L d))‖]

theorem full_mode (h : ∀ n, (u n).IsState) (hd : Clean u x) (ha : Aligned u x p)
    (hp : ∀ n, ‖p n‖ = 1) (a : Mode d) (hh : Truncated h x p a) :
    TraceSmall x (fun n e => actual (u n) a e - target (p n) a e) := by
  let z := fun n => spin (p n)
  have hz (n) : ‖z n‖ = 1 := spin_unit (hp n)
  have hq : Quiet (fun n => holes (h n)) z x (L d) :=
    quiet_low _ hz h hd ha (fun n => (hp n).le) (fun n => holes_le (h n) (hp n))
  have hhole := (hq.band hz (fun n => holes_bound (h n)) (cut_supported a)).small hz
  have hopp := opposite_small h hd ha (fun n => (hp n).le)
    (fun n => spin_unit (spin_neg (hp n))) (fun n => Or.inr (anti_fix (hp n))) a
  let V := fun n e => response (h n) (packet (z n) (cut a) e)
  have hs : Small x (fun n e => amplitude (h n) a e - V n e) := by
    have he : (fun n e => amplitude (h n) a e - V n e) =
        fun n e => (amplitude (h n) a e - response (h n) (both (p n) (cut a) e))
          + response (h n) (packet (spin (-(p n))) (cut a) e) := by
      funext n e
      simp only [both,map_add,V,z]
      abel
    rw [he]
    exact Small.add hh hopp
  have hr : TraceSmall x (fun n e => ‖amplitude (h n) a e‖^2 - ‖V n e‖^2) := by
    intro w hw
    exact Small.perturb (U := fun n => amplitude (h n) a) (V := V) hs w hw
      (fun k _ e => uniform_packet (x := x) (cut a) w hz (fun i => response_bound (h i)) k e)
  intro w hw
  obtain ⟨t,ht,ht'⟩ := trace_sub hr hhole.squares w hw
  refine ⟨t,ht,fun k n e ho he => ?_⟩
  refine le_trans (le_of_eq ?_) (ht' k n e ho he)
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [amplitude_sq (h k), target_packet (hp k) a
    (test_l1 Metric.isOpen_ball.measurableSet measure_ball_ne_top (he i)), holes_sq]
  unfold V z
  congr 1
  ring

theorem empty_mode (h : ∀ n, (u n).IsState) (hd : Clean u x)
    (ha : Aligned u x (fun _ => 0)) (hp : ∀ n, ‖p n‖ = 1)
    (a : Mode d) (hh : Truncated h x p a) :
    TraceSmall x (fun n e => actual (u n) a e - 0) := by
  have hs {z : ℕ → Spinor} (hz : ∀ n, ‖z n‖ = 1) :=
    opposite_small h hd ha (fun _ => by simp) hz (fun _ => Or.inl rfl) a
  have hsmall := Small.add (hs fun n => spin_unit (hp n)) (hs fun n => spin_unit (spin_neg (hp n)))
  have h' : Small x (fun n e => amplitude (h n) a e) := by
    simpa only [both,map_add,sub_add_cancel] using Small.add hh hsmall
  simp_rw [sub_zero,fun n => amplitude_sq (h n) a]
  exact h'.squares

theorem distance_of_modes {q : ℕ → Wave d → ℝ} {b : ℕ → Fin d.toNat → Wave d → ℝ}
    (h : TraceSmall x (fun n e => (u n).gammaForm e - q n e))
    (hg : ∀ a, TraceSmall x (fun n e => (u n).gradForm a e - b n a e))
    {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∀ᶠ n in atTop, LocalDistance (u n) (Metric.ball (x n) w) (q n) (b n) η := by
  obtain ⟨t,ht,ht'⟩ := h w hw
  choose g hg hg' using fun a => hg a w hw
  have hs := ht.add (tendsto_finsetSum Finset.univ (fun a _ => hg a))
  filter_upwards [hs.eventually_lt_const (by simpa using hη : 0 + ∑ _ : Fin d.toNat, (0:ℝ) < η)]
    with n hn
  exact ⟨_,fun a => g a n,hn.le,ht' n,fun a => hg' a n⟩

end Rigidity
end RoundDrop
