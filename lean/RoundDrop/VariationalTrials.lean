-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalFrame
public import HubbardRegion.Existence.Cut

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j}

/-- A set of positive volume meets arbitrarily many disjoint balls in
positive volume. No interior point of the set is required. -/
lemma positive_balls {S : Set (Space d)} (hs : volume S ≠ 0) (m : ℕ) :
    ∃ (p : Fin m → Space d) (r : Fin m → ℝ), (∀ i, 0 < r i) ∧
      (∀ i, 0 < volume (Metric.ball (p i) (r i) ∩ S)) ∧
      Pairwise (fun i k => Disjoint (Metric.ball (p i) (r i)) (Metric.ball (p k) (r k))) := by
  let μ := volume.restrict S
  have : Nonempty (Fin d.toNat) := ⟨firstAxis d⟩
  have hinf : μ.support.Infinite := by
    intro hfin
    have hmem : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
    have hle : μ Set.univ ≤ μ μ.support := measure_mono_ae (hmem.mono fun _ hx _ => hx)
    have hz : μ μ.support = 0 := le_antisymm
      ((show μ ≤ volume from Measure.restrict_le_self) μ.support |>.trans_eq
        (hfin.measure_zero volume)) bot_le
    apply hs
    have ht : μ Set.univ = 0 := le_antisymm (hle.trans_eq hz) bot_le
    simpa only [μ,Measure.restrict_apply_univ] using ht
  let e := hinf.natEmbedding _
  let p : Fin m → Space d := fun i => (e i.val).val
  have hp : Function.Injective p := fun _ _ he =>
    Fin.val_injective (e.injective (Subtype.ext he))
  obtain ⟨U,hu,hd⟩ := (Set.finite_range p).t2_separation
  choose r hr hsub using fun i => Metric.isOpen_iff.mp (hu (p i)).2 (p i) (hu (p i)).1
  refine ⟨p,r,hr,fun i => ?_, fun i k hik => ?_⟩
  · have hx : p i ∈ μ.support := (e i.val).property
    have hb := (Measure.mem_support_iff_forall _).mp hx _ (Metric.ball_mem_nhds _ (hr i))
    rwa [show μ = volume.restrict S from rfl, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      at hb
  · exact (hd (Set.mem_range_self i) (Set.mem_range_self k) (hp.ne hik)).mono (hsub i) (hsub k)

/-- Normalize the product of a single orbital and a smooth bump in a ball
carrying nonzero orbital mass. -/
lemma local_multiplier {f : Space d → Spinor} (hf : MemLp f 2 volume)
    {p : Space d} {r : ℝ} (hr : 0 < r)
    (hs : 0 < volume (Metric.ball p r ∩ Function.support f)) :
    ∃ a : Space d → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      Function.support a ⊆ Metric.ball p r ∧ (∫ x, ‖a x • f x‖ ^ 2) = 1 := by
  let b : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let q := fun x => ‖b x • f x‖ ^ 2
  have hb : MemLp (fun x => b x • f x) 2 volume :=
    (show MemLp (⇑b) ∞ volume from b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport).smul hf
  have hq : 0 < ∫ x, q x := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
      (hb.integrable_norm_pow (p := 2) (by decide))).mpr
    refine hs.trans_le (measure_mono ?_)
    rintro x ⟨hx,hf'⟩
    have hn : b x ≠ 0 := by
      change x ∈ Function.support (⇑b)
      rw [b.support_eq]
      exact hx
    exact (pow_pos (norm_pos_iff.mpr (smul_ne_zero hn hf')) 2).ne'
  let c := (Real.sqrt (∫ x, q x))⁻¹
  refine ⟨fun x => c * b x, contDiff_const.mul b.contDiff, b.hasCompactSupport.mul_left, ?_, ?_⟩
  · intro x hx
    change x ∈ Metric.ball p b.rOut
    rw [← b.support_eq]
    exact fun hz => hx (by simp [show b x = 0 from hz])
  · have he (x) : ‖(c * b x) • f x‖ ^ 2 = c ^ 2 * q x := by
      rw [mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [he]
    rw [integral_const_mul]
    unfold c
    rw [inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']

lemma support_ne_zero (hf : Admissible (whole d) F) (k : Fin j) :
    volume (Function.support (F.value k)) ≠ 0 := by
  intro hz
  have he : gram (whole d) F k k = 0 := by
    change (∫ x, ⟪F.value k x,F.value k x⟫_ℂ) = 0
    apply integral_eq_zero_of_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
    simp [show F.value k x = 0 from not_not.mp hx]
  simp [hf.2.1] at he

/-- The form domain has orthonormal families of every finite size as soon
as one occupied orbital is available. -/
theorem frames (hf : Admissible (whole d) F) (k : Fin j) (m : ℕ) :
    ∃ G : Tuple d m, Frame F G := by
  obtain ⟨p,r,hr,hpos,hd⟩ := positive_balls (support_ne_zero hf k) m
  choose a ha hc hs hn using fun i => local_multiplier (f := F.value k)
    (hf.1 k).1 (hr i) (hpos i)
  let G : Tuple d m :=
    ⟨fun i => (Cutoff.trim (a i) F).value k, fun i => (Cutoff.trim (a i) F).grad k⟩
  refine ⟨G, ⟨fun i => Cutoff.trim_h1 (ha i) (hc i) hf.1 k, ?_, ?_⟩⟩
  · ext i l
    change (∫ x, ⟪a i x • F.value k x, a l x • F.value k x⟫_ℂ) = _
    rw [Matrix.one_apply]
    by_cases hil : i = l
    · subst l
      simp_rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, integral_complex_ofReal, hn]
      simp
    rw [ite_eq_right hil]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hi : a i x = 0
    · simp [hi]
    have hl : a l x = 0 := by
      by_contra hl
      exact Set.disjoint_left.mp (hd hil) (hs i hi) (hs l hl)
    simp [hl]
  · filter_upwards [fixed_self hf.2.2] with x hx i
    change fibreMap F x (a i x • F.value k x) = a i x • F.value k x
    have he : fibreMap F x (F.value k x) = F.value k x := hx k
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, he]

theorem nonempty (hf : Competitor (whole d) F) (hj : 1 ≤ j) (m : ℕ) :
    (energiesOn F m).Nonempty := by
  obtain ⟨G,hg⟩ := frames hf.1 ⟨0,hj⟩ m
  exact ⟨_,hg.mem hf⟩

end Variational
end RoundDrop
