-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityApprox
public import RoundDrop.RigidityAlignment
public import RoundDrop.RigidityRemainder

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

/-! ## Local rigidity for nearly filled and nearly empty balls

The proof first bounds the two spin channels on translates of the low
kernel. In the nearly filled case the channel parallel to the local spin
is tested against the holes of a contraction, while the other channel is
tested against the state itself. In the nearly empty case both channels
are tested against the state. Fourier uniqueness extends the bounds to
every square-integrable symbol supported in the open Fermi ball.
The Hilbert-Schmidt Bessel estimate in `kernel_trace` then controls all
finite diagonal tests simultaneously.

For the exterior of the Fermi ball, divide the test symbol by the high
multiplier with the denominator cut off near zero. Averaging in frequency
gives finite propagation in space. A linear combination of three such
averages leaves a third difference, whose weighted square is integrable
in dimensions two and three. The small symbol error is controlled by
Bessel's inequality and the finite-propagation term by the local defect.
This avoids any use of a uniform bound on the kinetic energy of unit balls.
-/

namespace Rigidity
open Orbitals

variable {d : Dim}

def Filled (u : Orbitals d) (x : Space d) (w η : ℝ) :=
  ∃ p : Direction, ‖p‖ = 1 ∧ magnetMass u p x w ≤ η ∧
    LocalDistance u (Metric.ball x w) (seaForm p) (seaGradForm p) η

def EmptyRegion (u : Orbitals d) (x : Space d) (w η : ℝ) :=
  LocalDistance u (Metric.ball x w) 0 0 η

theorem filled_uniform (ha : Approximation d) {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∃ n : ℕ, ∀ u : Orbitals d, u.IsState → ∀ x, u.defect (Metric.ball x (n+1)) ≤ stepSize n →
      volume (Metric.ball x (n+1) \ u.occupied) ≤ ENNReal.ofReal (stepSize n) → Filled u x w η := by
  by_contra! hn
  choose u h x hb ho hbad using hn
  obtain ⟨p,hp,he⟩ := full_alignment h hb ho
  have hd := clean_of_bound h hb
  have hs (a : Mode d) := full_mode h hd he hp a (truncation ha h hd hp a)
  have ht := distance_of_modes (u := u) (x := x) (q := fun n => seaForm (p n))
    (b := fun n => seaGradForm (p n)) (hs none) (fun a => hs (some a)) hw hη
  obtain ⟨k,hk,hk'⟩ := (ht.and ((he w hw).eventually_lt_const hη)).exists
  exact hbad k ⟨p k,hp k,hk'.le,hk⟩

theorem empty_uniform (ha : Approximation d) {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∃ n : ℕ, ∀ u : Orbitals d, u.IsState → ∀ x, u.defect (Metric.ball x (n+1)) ≤ stepSize n →
      volume (Metric.ball x (n+1) ∩ u.occupied) ≤ ENNReal.ofReal (stepSize n) →
      EmptyRegion u x w η := by
  by_contra! hn
  choose u h x hb ho hbad using hn
  have hd := clean_of_bound h hb
  have he := empty_alignment h ho
  have hp : ∀ _ : ℕ, ‖north‖ = 1 := fun _ => north_unit
  have hs (a : Mode d) := empty_mode h hd he (p := fun _ => north) hp a
    (truncation ha h hd hp a)
  have ht := distance_of_modes (u := u) (x := x) (q := fun _ => 0)
    (b := fun _ => 0) (hs none) (fun a => hs (some a)) hw hη
  obtain ⟨k,hk⟩ := ht.exists
  exact hbad k hk

end Rigidity

open Rigidity

/-- Combine the two cases with common radii and tolerances. -/
theorem rigidity_uniform_of_approximation {d : Dim} (ha : Approximation d)
    {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ u : Orbitals d, u.IsState → ∀ x,
      u.defect (Metric.ball x r) ≤ δ →
      (volume (Metric.ball x r \ u.occupied) ≤ ENNReal.ofReal δ → Filled u x w η) ∧
      (volume (Metric.ball x r ∩ u.occupied) ≤ ENNReal.ofReal δ → EmptyRegion u x w η) := by
  obtain ⟨m,hm⟩ := filled_uniform ha hw hη
  obtain ⟨n,hn⟩ := empty_uniform ha hw hη
  refine ⟨max ((m:ℝ)+1) ((n:ℝ)+1),min (stepSize m) (stepSize n),by positivity,
    lt_min (Rigidity.inv_pos m) (Rigidity.inv_pos n),fun u h x hd => ⟨?_,?_⟩⟩
  · intro ho
    have hs := Metric.ball_subset_ball (x := x) (le_max_left ((m:ℝ)+1) ((n:ℝ)+1))
    exact hm u h x ((defect_mono h hs).trans (hd.trans (min_le_left _ _)))
      ((measure_mono (Set.sdiff_subset_sdiff_left hs)).trans
        (ho.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
  · intro ho
    have hs := Metric.ball_subset_ball (x := x) (le_max_right ((m:ℝ)+1) ((n:ℝ)+1))
    exact hn u h x ((defect_mono h hs).trans (hd.trans (min_le_right _ _)))
      ((measure_mono (Set.inter_subset_inter_left _ hs)).trans
        (ho.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))))

theorem local_rigidity_of_approximation {d : Dim} (ha : Approximation d) : LocalRigidity d := by
  intro C w η _ hw hη
  obtain ⟨r,δ,hr,hδ,h⟩ := rigidity_uniform_of_approximation ha hw hη
  exact ⟨r,δ,hr,hδ,fun u hu _ => h u hu⟩

namespace Rigidity

/-- The adjoint test multiplier on the exterior of the Fermi ball can
be written as a finite-propagation multiple of the high symbol plus
a multiplier of arbitrarily small L² norm. -/
theorem approximation (d : Dim) : Approximation d := by
  intro a ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨j,hj⟩ := ((gap_small a).eventually_lt_const he).exists
  let m := ratio a (scale j)
  have hm : Continuous m := ratio_cont a (Rigidity.scale_pos j)
  have hb := ratio_bound a (Rigidity.scale_pos j)
  have hd := ratio_decay a (Rigidity.scale_pos j) (scale_le j)
  obtain ⟨b,hb'⟩ := average_exists d
  obtain ⟨hr,hl⟩ := rem_small hb' hm hb hd
  obtain ⟨n,hn⟩ := (hl.eventually_lt_const he).exists
  let g := gap a j - remainder b m n
  have hg : MemLp g 2 volume := (gap_mem a j).sub (hr n)
  obtain ⟨T,R,hR,hT,hprop⟩ := local_smooth hb' hm.measurable hb (Rigidity.scale_pos n)
  refine ⟨hg.toLp g,T,R,?_,hR,hprop,fun e => ?_⟩
  · have h₁ := ((gap_mem a j).integrable_norm_pow (p := 2) (by decide)).const_mul (2:ℝ)
    have h₂ := ((hr n).integrable_norm_pow (p := 2) (by decide)).const_mul (2:ℝ)
    rw [WeakFourier.norm_toLp_sq]
    refine (integral_mono (hg.integrable_norm_pow (p := 2) (by decide)) (h₁.add h₂) ?_).trans ?_
    · intro x
      simpa only [g,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg,norm_neg] using
        sq_add_le (gap a j x) (-remainder b m n x)
    rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul]
    linarith only [hj,hn]
  filter_upwards [hg.coeFn_toLp,cut_ae a,hT e] with ξ hx hc ht
  rw [hx,hc,ht,smul_smul,← add_smul,← add_smul]
  congr 1
  simp only [g,Pi.sub_apply,gap,remainder,m]
  ring

end Rigidity

/-- The radius and tolerance in Lemma 2.3 can be chosen for all states
without a unit-ball kinetic bound. -/
theorem local_rigidity_uniform (d : Dim) {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ u : Orbitals d, u.IsState → ∀ x,
      u.defect (Metric.ball x r) ≤ δ →
      (volume (Metric.ball x r \ u.occupied) ≤ ENNReal.ofReal δ →
        ∃ p : Direction, ‖p‖ = 1 ∧
          (∫ y in Metric.ball x w, ‖u.magnet y - p‖^2) ≤ η ∧
          LocalDistance u (Metric.ball x w) (seaForm p) (seaGradForm p) η) ∧
      (volume (Metric.ball x r ∩ u.occupied) ≤ ENNReal.ofReal δ →
        LocalDistance u (Metric.ball x w) 0 0 η) :=
  rigidity_uniform_of_approximation (Rigidity.approximation d) hw hη

/-- Lemma 2.3. Both conclusions hold uniformly for all states with the
given local defect and occupancy bounds. -/
theorem local_rigidity (d : Dim) : LocalRigidity d :=
  local_rigidity_of_approximation (Rigidity.approximation d)

end RoundDrop
