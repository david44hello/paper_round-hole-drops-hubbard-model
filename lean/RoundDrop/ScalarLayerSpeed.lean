-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.ScalarLayerCharge

@[expose] public section
noncomputable section
namespace RoundDrop.Splice.ScalarLayer

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Classical

variable {d : Dim} {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d}
  {m : Space d → Direction} {w D : ℝ} {x : Space d}

variable {f g : Space d → ℝ} {A B L : ℝ}

/-- A bound on the squared slope from increments based at x. This does
not require differentiability of any of the piecewise linear factors. -/
def SlopeSq (f : Space d → ℝ) (x : Space d) (A : ℝ) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k^2 ≤ A ∧ ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ k * ‖y-x‖

lemma SlopeSq.flat {c : ℝ} (hf : f =ᶠ[𝓝 x] fun _ => c) (ha : 0 ≤ A) :
    SlopeSq f x A := by
  refine ⟨0,le_rfl,by simpa using ha,?_⟩
  filter_upwards [hf] with y hy
  rw [hy,hf.eq_of_nhds,sub_self,norm_zero,zero_mul]

lemma SlopeSq.mul (hf : SlopeSq f x A) (hg : SlopeSq g x B)
    (rf : ∀ y, f y ∈ Set.Icc (0:ℝ) 1) (rg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) :
    SlopeSq (fun y => f y * g y) x (2*A + 2*B) := by
  obtain ⟨k,hk,ha,hf⟩ := hf
  obtain ⟨l,hl,hb,hg⟩ := hg
  refine ⟨k+l,add_nonneg hk hl,by nlinarith only [ha,hb,sq_nonneg (k-l)],?_⟩
  filter_upwards [hf,hg] with y hy hz
  rw [add_mul]
  exact (mul_change (rf y) (rg x)).trans (add_le_add hy hz)

lemma SlopeSq.derivative (hf : SlopeSq f x A) : ‖fderiv ℝ f x‖^2 ≤ A := by
  obtain ⟨k,hk,ha,hf⟩ := hf
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lip' ℝ hk hf) 2).trans ha

lemma SlopeSq.grad (hf : SlopeSq f x A) : SpinFrame.gradSq f x ≤ d.toNat * A := by
  calc
    _ ≤ ∑ _i : Fin d.toNat, A := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : ‖fderiv ℝ f x (axis i)‖ ≤ ‖fderiv ℝ f x‖ := by
        simpa [axis] using (fderiv ℝ f x).le_opNorm (axis i)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hf.derivative
    _ = _ := by simp

lemma blend_slope (hD : 0 < D) (hw : 1 ≤ w) (hi : x ∈ Q.inside w)
    (hd : Q.depth x ≤ 3*w) (hm : Continuous m) (hf : DifferentiableAt ℝ m x)
    (hu : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (hs : ‖m x - u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ D * u.D₃ x) :
    SlopeSq (blend Q e w m) x (4000 * charge Q e u w D x) := by
  have hc := charge_pos (Q := Q) (e := e) (u := u) (w := w) (x := x) hD
  rcases lt_or_ge (16 * charge Q e u w D x) 1 with h|h
  · obtain ⟨c,hflat,_⟩ := blend_flat hD hw hi hd h hm hu hs
    exact SlopeSq.flat hflat (mul_nonneg (by norm_num) hc)
  rcases lt_or_ge (Q.depth x) (-1) with ht|ht
  · have he := far_blend e m hw ht
    refine ⟨1,zero_le_one,by linarith only [h],?_⟩
    filter_upwards [he] with y hy
    rw [hy,he.eq_of_nhds]
    exact tail_move Q e y x
  have hb := buffer_charge (e := e) (show x ∈ buffer Q w from ⟨ht,hd⟩) hs
  refine ⟨11 + 4 * ‖fderiv ℝ m x‖,by positivity,?_,local_blend_move Q e hw hf⟩
  nlinarith only [hb,h,sq_nonneg ‖m x - u.magnet x‖,sq_nonneg (11 - 4 * ‖fderiv ℝ m x‖)]

lemma gates_slope (hD : 0 < D) (hw : 1 ≤ w) (hL : 0 < L)
    (ha : Moves (gate θ Q w) (L/w)) (hp : Moves (outGate θ Q w) (L/w))
    (hd : Q.depth x ≤ 3*w) :
    SlopeSq (gate θ Q w) x (L^2 * charge Q e u w D x) ∧
      SlopeSq (outGate θ Q w) x (L^2 * charge Q e u w D x) := by
  rcases lt_or_ge (Q.depth x) (-w) with h|h
  · have he := (Shell.depth_lip Q).continuous.continuousAt.eventually (gt_mem_nhds h)
    have hn : 0 ≤ L^2 * charge Q e u w D x := mul_nonneg (sq_nonneg _) (charge_pos hD)
    exact ⟨SlopeSq.flat (c := 0) (he.mono fun y hy => (gate_outer θ hw (le_of_lt hy)).1) hn,
      SlopeSq.flat (c := 1) (he.mono fun y hy => (gate_outer θ hw (le_of_lt hy)).2) hn⟩
  have hs := shell_charge (e := e) (u := u) hD (show x ∈ shell Q w from ⟨h,hd⟩)
  have h₁ : 0 ≤ L/w := div_nonneg hL.le (zero_le_one.trans hw)
  have h₂ : (L/w)^2 ≤ L^2 * charge Q e u w D x := by
    rw [div_pow]
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hs (sq_nonneg L)
  exact ⟨⟨L/w,h₁,h₂,Eventually.of_forall fun y => ha y x⟩,
    ⟨L/w,h₁,h₂,Eventually.of_forall fun y => hp y x⟩⟩

def compactAmp (θ : Cutoff) (Q : Window d) (e : Exterior) (w : ℝ)
    (m : Space d → Direction) (x : Space d) := gate θ Q w x * blend Q e w m x

def exteriorAmp (θ : Cutoff) (Q : Window d) (e : Exterior) (w : ℝ)
    (m : Space d → Direction) (x : Space d) := outGate θ Q w x * blend Q e w m x

def coefficient (d : Dim) (L : ℝ) := (d.toNat + 1 : ℝ) * (2*L^2 + 8000)

lemma coefficient_lower (d : Dim) (L : ℝ) : 16 ≤ coefficient d L := by
  have h : (1:ℝ) ≤ d.toNat + 1 := le_add_of_nonneg_left (by positivity)
  exact le_trans (by nlinarith : (16 : ℝ) ≤ 2*L^2+8000)
    (le_mul_of_one_le_left (by positivity) h)

lemma coefficient_pos (d : Dim) (L : ℝ) : 0 < coefficient d L :=
  lt_of_lt_of_le (by norm_num) (coefficient_lower _ _)

lemma speed (hD : 0 < D) (hw : 1 ≤ w) (hL : 0 < L)
    (ha : Moves (gate θ Q w) (L/w)) (hp : Moves (outGate θ Q w) (L/w))
    (hi : x ∈ Q.inside w) (hm : Continuous m) (hf : DifferentiableAt ℝ m x)
    (hu : x ∈ u.occupied → ‖u.spin x‖ = 1)
    (hs : ‖m x - u.magnet x‖^2 + ‖fderiv ℝ m x‖^2 ≤ D * u.D₃ x) :
    SpinFrame.gradSq (compactAmp θ Q e w m) x + ‖fderiv ℝ (exteriorAmp θ Q e w m) x‖^2 ≤
      coefficient d L * charge Q e u w D x := by
  rcases le_or_gt (Q.depth x) (3*w) with h|h
  · obtain ⟨h₁,h₂⟩ := gates_slope (e := e) (u := u) hD hw hL ha hp h
    have hb := blend_slope (e := e) hD hw hi h hm hf hu hs
    have hra := gate_range θ Q w
    have hrp := out_range θ Q w
    have hrb := blend_range Q e w m
    refine (add_le_add (h₁.mul hb hra hrb).grad (h₂.mul hb hrp hrb).derivative).trans ?_
    unfold coefficient
    ring_nf
    exact le_rfl
  have he := (Shell.depth_lip Q).continuous.continuousAt.eventually
    (lt_mem_nhds (by linarith : 2*w < Q.depth x))
  have h₁ : compactAmp θ Q e w m =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [he] with y hy
    rw [compactAmp,(gate_deep θ hw (le_of_lt hy)).1,zero_mul]
  have h₂ : exteriorAmp θ Q e w m =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [he] with y hy
    rw [exteriorAmp,(gate_deep θ hw (le_of_lt hy)).2,zero_mul]
  have hn := mul_nonneg (coefficient_pos d L).le
    (charge_pos (Q := Q) (e := e) (u := u) (w := w) (x := x) hD)
  simpa [SpinFrame.gradSq,h₁.fderiv_eq,h₂.fderiv_eq] using hn

end RoundDrop.Splice.ScalarLayer
