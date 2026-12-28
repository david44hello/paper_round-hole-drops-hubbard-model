-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowLocal
public import RoundDrop.WindowAverage
public import RoundDrop.CompactPhase
public import RoundDrop.Identity
public import RoundDrop.TiltCost
public import HubbardRegion.Size.Bounds

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Ortho HubbardSurface.Sec1
open Metric
variable {d : Dim} {j : ℕ} {F : Tuple d j} {c C r δ : ℝ}

lemma unit_control (hd : DensityIdentity d) :
    ∃ L : ℝ, 0 < L ∧ ∀ j : ℕ, 1 ≤ j → ∀ F : Tuple d j, Minimizes (whole d) F →
      (pureState F).UnitBound L := by
  obtain ⟨L,hL,h⟩ := hd
  refine ⟨L,hL,fun j hj F hf y => ?_⟩
  have hi : Integrable (kineticDensity F) volume := integrable_cost hf.1.1.1
  have ht := integrable_finsetSum Finset.univ (fun i _ => slope_int (hf.1.1.1 i))
  refine le_trans ?_ ((h j hj F hf).2.1 y)
  apply integral_mono_ae (hi.congr (pure_kinetic hf.1).symm).integrableOn ht.integrableOn
  filter_upwards [ae_restrict_of_ae (pure_kinetic hf.1),ae_restrict_of_ae (form_le hf.1)]
    with s he hle
  rw [he]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => hle (F.grad i a s)

lemma translation_bound (hs : (pureState F).IsState)
    {A : Set (Space d)} (hm : MeasurableSet A) (he : A =ᵐ[volume] phase F) :
    OptimalBalls.vExc A ≤ (pureState F).defect Set.univ := by
  have h₃ := hs.translation_cost hm (show A =ᵐ[volume] (pureState F).occupied by rwa [pure_region])
  rw [Orbitals.defect,setIntegral_univ]
  refine h₃.trans (integral_mono_ae hs.translate_integrable hs.defects_integrable.1 ?_)
  filter_upwards [hs.defect_positive] with s h₁
  exact le_add_of_nonneg_left (add_nonneg h₁ (tsum_nonneg fun i => mul_nonneg (hs.weights i).1
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

lemma small_average (hb : Size.Bounds d c C) (hδ : 0 < δ) (K : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ F : Tuple d j, Minimizes (whole d) F →
      K * surfaceScale d j < volume.real (phase F) * δ := by
  let A := K + Size.volumeFactor d C * δ
  have hρ := rhoStarConst_pos d
  have h₁ : Tendsto (fun j : ℕ => A * (surfaceScale d j / j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (surface_small d).const_mul A
  filter_upwards [eventually_ge_atTop 1,h₁.eventually_lt_const
    (by positivity : 0 < (rhoStarConst d)⁻¹ * δ)] with j hj hs
  intro F hf
  have he : -(Size.volumeFactor d C * surfaceScale d j) ≤
      volume.real (phase F) - (rhoStarConst d)⁻¹ * j := (abs_le.mp (Size.precise_volume hb hj hf)).1
  rw [← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr (show 0 < j from hj))] at hs
  unfold A at hs
  linarith only [hs,mul_le_mul_of_nonneg_right he hδ.le]

/-- The total defect is sublinear, while the occupied volume is linear.
For every fixed radius, translation control gives a ball where the
defect and the missing volume are simultaneously small. -/
theorem good_balls (hb : Size.Bounds d c C) (hx : ExcessBound d)
    (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∀ F : Tuple d j, Minimizes (whole d) F →
      ∃ y : Space d, (pureState F).defect (ball y r) ≤ δ ∧
        volume (ball y r \ (pureState F).occupied) ≤ ENNReal.ofReal δ := by
  obtain ⟨M,hM,hcost⟩ := Compact.minimizer_control hb hx
  obtain ⟨L,hL,hshift⟩ := OptimalBalls.symmDiff_translate_le (d := d.toNat) (by cases d <;> decide)
  let K := volume.real (ball (0 : Space d) r) * (M + L*(1+r)*M)
  filter_upwards [eventually_ge_atTop 1,small_average hb hδ K] with j hj hsmall
  intro F hf
  have hs := (state_of_min hb hj hf).1
  let A := HubbardRegion.support (whole d) F
  obtain ⟨hk,_,he⟩ := ((HubbardRegion.theorem_1_2 d).1 j hj).1 F hf
  have hm : MeasurableSet A := hk.measurableSet
  have hv : volume A ≠ ⊤ := hk.measure_lt_top.ne
  have he' : A =ᵐ[volume] phase F := he
  have h₁ := hcost j hj F hf
  have h₂ := (translation_bound hs hm he').trans h₁
  have h₃ : (∫ x, (pureState F).defects x) ≤ M * surfaceScale d j := by
    simpa only [Orbitals.defect,setIntegral_univ] using h₁
  have h₄ (z : Space d) (hz : ‖z‖ < r) :
      volume.real (symmDiff A (OptimalBalls.translate A z)) ≤ L*(1+r)*M*surfaceScale d j := by
    refine (hshift A hm hv z).trans ?_
    rw [mul_assoc (L*(1+r))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : 1+‖z‖ ≤ 1+r) hL.le)
      h₂ (integral_nonneg fun _ => measureReal_nonneg) (by positivity)
  have h₅ := hsmall F hf
  rw [show volume.real (phase F) = volume.real A by
    unfold Measure.real; rw [measure_congr he']] at h₅
  obtain ⟨y,hy,hy'⟩ := full_ball hm hv hs.defects_integrable.1 hs.defects_integrable.2 h₃ h₄
    (δ := δ) (by unfold K at h₅; linarith only [h₅])
  refine ⟨y,hy,?_⟩
  rw [pure_region]
  have hh : (ball y r \ A) =ᵐ[volume] (ball y r \ phase F) := by
    filter_upwards [he'] with x hx'
    exact propext (by simp [show x ∈ A ↔ x ∈ phase F from Iff.of_eq hx'])
  rwa [← measure_congr hh]

theorem local_seas (hb : Size.Bounds d c C) (hx : ExcessBound d)
    (hd : DensityIdentity d) (h : LocalRigidity d) : LocalSeas d := by
  intro R η hR hη
  obtain ⟨L,hL,hu⟩ := unit_control hd
  obtain ⟨r,δ,hr,hδ,ha⟩ := h L R η hL hR hη
  filter_upwards [eventually_ge_atTop 1,good_balls hb hx hr hδ] with j hj hg
  intro F hf
  obtain ⟨y,hy,hv⟩ := hg F hf
  obtain ⟨p,hp,_,hl⟩ := (ha _ (state_of_min hb hj hf).1 (hu j hj F hf) y hy).1 hv
  exact ⟨y,p,hp,hl⟩

end RoundDrop.SpectralWindow

namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion

/-- Lemma 7.1, first assertion, conditional only on Lemma 2.3.
Uses the proved tilted inequality for Lemma 2.1 and the unconditioned
bounds of Lemma 2.2. No eigenvalue existence assertion is needed. -/
theorem levelLimit_of_localRigidity {d : Dim} (h : LocalRigidity d) : LevelLimit d := by
  obtain ⟨c,C,hb⟩ := Size.energy_bounds d
  exact SpectralWindow.levelLimit_of_local_seas
    (SpectralWindow.local_seas hb (defects_of_tilt (tilted_bound d)) (density_of_bounds hb) h)

end RoundDrop
