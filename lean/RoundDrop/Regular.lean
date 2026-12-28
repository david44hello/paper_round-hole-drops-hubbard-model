-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Leakage
public import HubbardRegion.Size.Volume
public import HubbardRegion.Size.Uniform

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
open scoped FourierTransform
variable {d : Dim} {j : ℕ} {F : Tuple d j} {c C : ℝ}

theorem volume_from_size (hb : Size.Bounds d c C) : DensityVolume d := by
  have hρ := rhoStarConst_pos d
  refine ⟨rhoStarConst d * Size.volumeFactor d C, mul_pos hρ (Size.volumeFactor_pos hb),
    fun j hj F hf => ?_⟩
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (Size.precise_volume hb hj hf)).2 hρ.le
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at h
  change rhoStarConst d * (volume (phase F)).toReal ≤
    (j:ℝ) + rhoStarConst d * Size.volumeFactor d C * Size.skin d j
  linarith only [h]

theorem density_cap (hb : Size.Bounds d c C) :
    ∃ M : ℝ, 0 < M ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
      ∀ᵐ x ∂volume, density F x ≤ M := by
  obtain ⟨a,V,_,hv,h⟩ := Size.local_regular hb
  refine ⟨V^2, pow_pos hv _, fun j hj F hf => ?_⟩
  filter_upwards [((h j hj).1 F hf).2.1] with x hx
  exact (Real.sqrt_le_iff.mp hx).2

theorem bounded_region (hj : 1 ≤ j) (hf : Minimizes (whole d) F) :
    ∃ R : ℝ, ∀ᵐ x ∂volume, x ∈ phase F → ‖x‖ < R := by
  obtain ⟨hk,_,he⟩ := ((HubbardRegion.theorem_1_2 d).1 j hj).1 F hf
  obtain ⟨R,hR⟩ := hk.isBounded.subset_ball (0 : Space d)
  refine ⟨R,?_⟩
  filter_upwards [he] with x hx
  intro hp
  have hh := hR (show x ∈ HubbardRegion.support (whole d) F from hx.symm ▸ hp)
  simpa [Metric.mem_ball] using hh

theorem state_of_min (hb : Size.Bounds d c C) (hj : 1 ≤ j)
    (hf : Minimizes (whole d) F) : Represents F (pureState F) := by
  obtain ⟨M,_,hM⟩ := density_cap hb
  obtain ⟨R,hR⟩ := bounded_region hj hf
  exact pure_represents hf.1 ⟨M,hM j hj F hf⟩
    ⟨R, hR.mono fun _ h h' => (h h').le⟩

/-- Fourier regularity for a single H¹ spinor of bounded essential support. -/
def FiniteMomentum (d : Dim) : Prop :=
  ∀ (f : Space d → Spinor) (g : Fin d.toNat → Space d → Spinor), H1 (whole d) f g →
    Integrable f volume → (∃ R : ℝ, ∀ᵐ x ∂volume, R ≤ ‖x‖ → f x = 0) →
    Integrable (fun ξ => OptimalBalls.kin ξ * ‖𝓕 f ξ‖^2) volume

theorem regular_from_fourier (hb : Size.Bounds d c C) (hs : FiniteMomentum d) :
    RegularStates d := by
  intro j hj F hf
  refine ⟨(state_of_min hb hj hf).1, fun i => ?_⟩
  obtain ⟨R,hR⟩ := bounded_region hj hf
  have hc : ∀ᵐ x ∂volume, R ≤ ‖x‖ → F.value i x = 0 :=
    hR.mono fun _ h h' => zero_off_phase F (fun hp => (h hp).not_ge h') i
  have ht := hs _ _ (hf.1.1.1 i) (tupleL1 hf.1 i) ⟨R,hc⟩
  have hF : Continuous (𝓕 (F.value i)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (Space d)) Real.continuous_fourierChar
      continuous_inner (tupleL1 hf.1 i)
  refine ht.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · unfold OptimalBalls.kin
    fun_prop
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    (max_le (sub_le_self _ (kappaConst_pos d).le) (sq_nonneg _)) (sq_nonneg _)

theorem uniform_from_excess (hb : Size.Bounds d c C) (hs : FiniteMomentum d)
    (he : ExcessBound d) : UniformDensity d := by
  have h : SurfaceOrder d :=
    ⟨C,hb.pos.trans hb.large,fun j hj => ⟨(le_add_of_nonneg_right
      (mul_nonneg hb.pos.le (scale_pos d hj).le)).trans (hb.low j hj),hb.high j hj⟩⟩
  exact density_of_excess (regular_from_fourier hb hs) h (volume_from_size hb) he

end RoundDrop
