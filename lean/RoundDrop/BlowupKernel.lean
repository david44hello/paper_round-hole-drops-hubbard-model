-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.BlowupPath

@[expose] public section
noncomputable section
namespace RoundDrop.Blowup

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open Metric

variable {d : Dim}

/-- Remaining cutoff construction. The physical mean divided by L is
required to be a smooth function of the reduced width w/L and the
scaled point. Only values at small positive widths are prescribed, so
the representing function may be cut off in its first variable. -/
def KernelIdentity (d : Dim) : Prop :=
  ∃ θ : RoundDrop.Cutoff, ∀ Q : Window d, 0 < Q.s → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
    ∃ (ν : Measure (Space d)) (H : ℝ × Space d → ℝ),
      IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, SmallShift Q δ y) ∧
      ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ w : ℝ, 1 ≤ w → ∀ᶠ j in atTop, ∀ z x : Space d, meanCut θ Q j z δ w ν x =
        stretch d j * H (w * (stretch d j)⁻¹, scaledPoint j z x)

variable {θ : RoundDrop.Cutoff} {Q : Window d} {δ : ℝ} {j : ℕ} {y x : Space d} {t : ℝ}

private lemma deep_inside (hj : 1 ≤ j) (hs : 0 < Q.s) (hd : δ ≤ 1/8) (hδ : 0 < δ)
    (hy : SmallShift Q δ y) (ht : t ∈ radii Q.s δ (stretch d j))
    (hl : 2 ≤ Q.s/8 * stretch d j) (hx : ∀ i, |Q.coord x i| ≤ Q.s/2) :
    2 ≤ (resize (moved Q j 0 y) t).depth (stretch d j • x) := by
  let L := stretch d j
  have hp : 0 < L := stretch_pos d hj
  let T := resize (moved Q j 0 y) t
  have : Nonempty (Fin d.toNat) := ⟨firstAxis d⟩
  have hu : rad T (L • x) ≤ L * (Q.s/2 + δ^2 * Q.s) := by
    apply ciSup_le
    intro i
    have he : scaledPoint j 0 (stretch d j • x) = x := by
      rw [scaledPoint,sub_zero,inv_smul_smul₀ hp.ne']
    unfold T
    rw [moved_coord hj, he, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hx i) (hy i))) hp.le
  have hv : δ^2 ≤ 1/8 := by nlinarith
  have hg : Q.s/8 + (Q.s/2 + δ^2*Q.s) ≤ (1-2*δ)*Q.s := by
    nlinarith [mul_le_mul_of_nonneg_right hv hs.le, mul_le_mul_of_nonneg_right hd hs.le]
  change 2 ≤ t - rad T (L • x)
  change 2 ≤ Q.s/8 * L at hl
  have hleft : (1-2*δ)*Q.s*L < t := ht.1
  linarith only [hu,hl,hleft,mul_le_mul_of_nonneg_right hg hp.le]

private lemma far_outside (hj : 1 ≤ j) (hs : 0 < Q.s) (hd : δ ≤ 1/8) (hδ : 0 < δ)
    (hy : SmallShift Q δ y) (ht : t ∈ radii Q.s δ (stretch d j)) (hx : x ∉ box Q) :
    (resize (moved Q j 0 y) t).depth (stretch d j • x) ≤ 0 := by
  by_contra! h
  have hp := stretch_pos d hj
  have he : scaledPoint j 0 (stretch d j • x) = x := by
    rw [scaledPoint,sub_zero,inv_smul_smul₀ hp.ne']
  apply hx
  intro i
  let T := resize (moved Q j 0 y) t
  have hi := (coord_le_rad T (stretch d j • x) i).trans_lt
    (show rad T (stretch d j • x) < t from sub_pos.mp h)
  unfold T at hi
  rw [moved_coord hj, he, abs_mul, abs_of_pos hp] at hi
  have hu : t < (1-δ)*Q.s*stretch d j := ht.2
  have hz := (mul_lt_mul_iff_right₀ hp).mp ((hi.trans hu).trans_eq (mul_comm _ _))
  have hh := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) hs.le
  linarith [abs_sub_abs_le_abs_sub (Q.coord x i) (Q.U.symm y i), hy i]

variable {ν : Measure (Space d)} [IsProbabilityMeasure ν]

private lemma mean_bounds (θ : RoundDrop.Cutoff)
    (hj : 1 ≤ j) (hs : 0 < Q.s) (hd : δ ≤ 1/8) (hδ : 0 < δ)
    (hy : ∀ᵐ y ∂ν, SmallShift Q δ y)
    (hl : 2 ≤ Q.s/8 * stretch d j) (x : Space d) :
    let v := meanCut θ Q j 0 δ 1 ν (stretch d j • x)
    let m := δ*Q.s*stretch d j
    (0 ≤ v ∧ v ≤ m) ∧ ((∀ i, |Q.coord x i| ≤ Q.s/2) → v = m) ∧ (x ∉ box Q → v = 0) := by
  let J := radii Q.s δ (stretch d j)
  let ρ := (volume : Measure ℝ).restrict J
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr
    (by unfold J radii; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let μ := ν.prod ρ
  let f (z : Space d × ℝ) := squared θ Q j 0 1 z (stretch d j • x)
  have hf : ∀ᵐ z ∂μ, SmallShift Q δ z.1 ∧ z.2 ∈ J :=
    (Measure.quasiMeasurePreserving_fst.ae hy).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))
  have hm : μ.real Set.univ = δ*Q.s*stretch d j := by
    unfold μ ρ J
    rw [← Set.univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ,
      radii_volume hs hδ (stretch_pos d hj)]
    simp
  constructor
  · constructor
    · exact integral_nonneg (fun _ => sq_nonneg _)
    · have hu : ‖∫ z, f z ∂μ‖ ≤ 1 * μ.real Set.univ :=
        norm_integral_le_of_norm_le_const (f := f) (ae_of_all _ fun z => squared_bound z _)
      rw [Real.norm_eq_abs, one_mul, hm] at hu
      exact (le_abs_self _).trans hu
  constructor
  · intro hx
    have he : f =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hf] with z hz
      have hi := deep_inside hj hs hd hδ hz.1 hz.2 hl hx
      simp only [f,squared,Window.cut,div_one,θ.after _ hi,one_pow]
    change (∫ z, f z ∂μ) = _
    rw [integral_congr_ae he, integral_const, hm, smul_eq_mul, mul_one]
  · intro hx
    have he : f =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hf] with z hz
      have hi := (far_outside hj hs hd hδ hz.1 hz.2 hx).trans zero_le_one
      simp only [f,squared,Window.cut,div_one,θ.before _ hi,zero_pow, ne_eq,
        OfNat.ofNat_ne_zero,not_false_eq_true]
    change (∫ z, f z ∂μ) = _
    rw [integral_congr_ae he, integral_zero]


/-- The identity for positive widths fixes the zero-width profile and
forces its support and plateau by passage to the limit. -/
theorem paths_of_kernel (h : KernelIdentity d) : SmoothProfiles d := by
  obtain ⟨θ,hθ⟩ := h
  refine ⟨θ,?_⟩
  intro Q hs δ hδ hd
  obtain ⟨ν,H,hν,hy,hh,hc,hr⟩ := hθ Q hs δ hδ hd
  let f (x : Space d) := (δ*Q.s)⁻¹ * H (0,x)
  have hpos := mul_pos hδ hs
  have hf : Smooth f := by
    have ht : HasCompactSupport (fun x : Space d => H (0,x)) := by
      apply HasCompactSupport.intro (hc.isCompact.image continuous_snd)
      intro x hx
      exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨(0,x),h,rfl⟩)
    exact ⟨contDiff_const.mul (hh.comp (contDiff_const.prodMk contDiff_id)),
      HasCompactSupport.mul_left (f := fun _ => (δ*Q.s)⁻¹) ht⟩
  have ha (x : Space d) :
      (0 ≤ H (0,x) ∧ H (0,x) ≤ δ*Q.s) ∧
      ((∀ i, |Q.coord x i| ≤ Q.s/2) → H (0,x) = δ*Q.s) ∧ (x ∉ box Q → H (0,x) = 0) := by
    have hlim : Tendsto (fun j => H ((stretch d j)⁻¹,x)) atTop (𝓝 (H (0,x))) :=
      (hh.continuous.tendsto _).comp
        ((tendsto_inv_atTop_zero.comp (stretch_large d)).prodMk_nhds tendsto_const_nhds)
    have hbase := (stretch_large d).const_mul_atTop (by positivity : 0 < Q.s/8)
    have hev : ∀ᶠ j in atTop,
        let v := H ((stretch d j)⁻¹,x)
        (0 ≤ v ∧ v ≤ δ*Q.s) ∧ ((∀ i, |Q.coord x i| ≤ Q.s/2) → v = δ*Q.s) ∧
        (x ∉ box Q → v = 0) := by
      filter_upwards [hr 1 le_rfl, hbase.eventually (eventually_ge_atTop 2),
        eventually_ge_atTop 1] with j hm hl hj
      have hL := stretch_pos d hj
      have he := hm 0 (stretch d j • x)
      rw [one_mul, scaledPoint, sub_zero, inv_smul_smul₀ hL.ne'] at he
      have ht := mean_bounds θ hj hs hd hδ hy hl x
      dsimp only at ht
      rw [he, mul_comm (δ*Q.s)] at ht
      exact ⟨⟨nonneg_of_mul_nonneg_right ht.1.1 hL,
        (mul_le_mul_iff_right₀ hL).mp ht.1.2⟩, fun h => mul_left_cancel₀ hL.ne' (ht.2.1 h),
        fun h => (mul_eq_zero.mp (ht.2.2 h)).resolve_left hL.ne'⟩
    exact ⟨⟨ge_of_tendsto hlim (hev.mono fun _ h => h.1.1),
      le_of_tendsto hlim (hev.mono fun _ h => h.1.2)⟩,
      fun hx => tendsto_nhds_unique (hlim.congr' (hev.mono fun _ h => h.2.1 hx)) tendsto_const_nhds,
      fun hx => tendsto_nhds_unique (hlim.congr' (hev.mono fun _ h => h.2.2 hx)) tendsto_const_nhds⟩
  have hp : Plateau Q f := by
    refine ⟨⟨hf.1.continuous.measurable,
      fun x => mul_nonneg (inv_pos.mpr hpos).le (ha x).1.1, ?_⟩, ?_, ?_⟩
    · intro x
      exact (inv_mul_le_iff₀ hpos).mpr (by rw [mul_one]; exact (ha x).1.2)
    · intro x hx
      unfold f
      rw [(ha x).2.1 hx, inv_mul_cancel₀ hpos.ne']
    · intro x hx
      unfold f
      rw [(ha x).2.2 hx, mul_zero]
  refine ⟨ν,f,hν,hy,hp,hf,?_⟩
  intro w hw
  have hw' := zero_lt_one.trans_le hw
  refine ⟨fun z => H (w*z.1,z.2),hh.comp (by fun_prop),?_,?_,hr w hw⟩
  · exact hc.comp_homeomorph ((Homeomorph.smulOfNeZero w hw'.ne' : ℝ ≃ₜ ℝ).prodCongr
      (Homeomorph.refl (Space d)))
  · intro x
    simp only [f,mul_zero,mul_inv_cancel_left₀ hpos.ne']

/-- Reduction to the geometric kernel identity, the BV inputs, extraction
and the earlier energy estimates. -/
theorem lower_of_kernel {c C : ℝ} (hb : Size.Bounds d c C) (hsize : SizeResult d)
    (hσ : 0 ≤ sigma d) (hx : ExcessBound d) (hcell : CubeBound d)
    (hex : Extraction d) (hgeom : KernelIdentity d)
    (hp : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β → CubePoincare p)
    (htan : ∀ p : LimitData d, Profile d p.E → PerimeterMeasure p.E p.β →
      ∀ᵐ x ∂p.β, Tangent p x) : Lower d :=
  lower_of_cube hb hsize hσ hx hcell hex (smoothing_of_paths hb hex (paths_of_kernel hgeom)) hp htan

end RoundDrop.Blowup
