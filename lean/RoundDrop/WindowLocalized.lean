-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowProject
public import RoundDrop.WindowBand

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open scoped FourierTransform
open HubbardSurface.Sec1 HubbardRegion.Ortho

variable {d : Dim} {j : ℕ} {F : Tuple d j} {p : Direction} {B : Set (Space d)}
  {f u : Space d → Spinor} {g w : Fin d.toNat → Space d → Spinor} {η : ℝ}

variable {ψ : Space d → ℝ} {hf : Competitor (whole d) F}

lemma Seed.trim (h : Seed B p η u w ψ) (hh : Projected hf u η f g) :
    H1 (whole d) (cut ψ f) (cutGrad ψ f g) := by
  have ht (a : Fin d.toNat) := Cutoff.smooth_product (v := axis a) (g := g a)
    hh.h1.1 (hh.h1.2 a).1 (hh.h1.2 a).2 h.smooth h.compact
  exact ⟨(ht (firstAxis d)).1,fun a => (ht a).2⟩

lemma Seed.trim_loss (h : Seed B p η u w ψ) (hh : Projected hf u η f g) :
    (∫ s, ‖cut ψ f s - u s‖^2) ≤ 3*η := by
  refine le_trans ?_ hh.loss
  have h₁ := mass_int (subtract_h1 (h.trim hh) h.h1)
  have h₂ := mass_int (subtract_h1 h.h1 hh.h1)
  refine integral_mono h₁ h₂ fun s => ?_
  simp only [cut]
  rw [show ψ s • f s - u s = ψ s • (f s - u s) by rw [smul_sub,h.equals],
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.bound s).1,norm_sub_rev]
  exact pow_le_pow_left₀ (mul_nonneg (h.bound s).1 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (h.bound s).2) _

lemma Seed.trim_spin (h : Seed B p η u w ψ) (hh : Projected hf u η f g)
    (hp : ‖p‖ = 1) :
    1 - 2 * Real.sqrt (3*η) ≤ ∫ s, ‖pauliProject p (cut ψ f s)‖^2 := by
  let Y : Wave d := ((pol p).comp_memLp' (h.trim hh).1).toLp _
  let X : Wave d := h.h1.1.toLp u
  have hy : ⇑Y =ᵐ[volume] fun s => pauliProject p (cut ψ f s) :=
    ((pol p).comp_memLp' (h.trim hh).1).coeFn_toLp
  have hx : ⇑X =ᵐ[volume] u := h.h1.1.coeFn_toLp
  have he : ‖Y-X‖^2 ≤ 3*η := by
    rw [wave_norm (wave_diff hy hx)]
    refine le_trans ?_ (h.trim_loss hh)
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (mass_int (subtract_h1 (h.trim hh) h.h1)) (Eventually.of_forall fun s => ?_)
    have ht := proj_norm_le hp (cut ψ f s - u s)
    change ‖pol p (cut ψ f s - u s)‖ ≤ _ at ht
    rw [map_sub,show pol p (u s) = u s from h.spin s] at ht
    exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hn : ‖X‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [wave_norm hx,h.unit,one_pow])
  have ht := norm_sub_norm_le X Y
  rw [hn,norm_sub_rev] at ht
  rw [← wave_norm hy]
  nlinarith only [ht,Real.le_sqrt_of_sq_le he,sq_nonneg (‖Y‖-1)]

def gradError (d : Dim) (η : ℝ) :=
  2 * (η + Real.sqrt (kappaConst d * (14*kappaConst d*η))) + 2*kappaConst d*η

/- Test the derivative density with ψ ∂ₐ(Γu). The low frequencies are
small by applying the derivative symbol to ψ Γu − u. -/
set_option maxHeartbeats 800000 in
lemma Seed.trim_deriv (h : Seed B p η u w ψ) (hh : Projected hf u η f g)
    (hp : ‖p‖ = 1) (hl : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) η)
    (hη : 0 < η) (a : Fin d.toNat) :
    (∫ s, ‖cutGrad ψ f g a s‖^2) ≤ gradError d η := by
  let D (s) := fderiv ℝ ψ s (axis (d := d) a) • f s
  let G (s) := ψ s • g a s
  have hψ : MemLp ψ ∞ volume := h.smooth.continuous.memLp_of_hasCompactSupport h.compact
  have hG : MemLp G 2 volume := hψ.smul (hh.h1.2 a).1
  have hd := (h.smooth.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := axis (d := d) a))
  have hψ' : MemLp (fun s => fderiv ℝ ψ s (axis a)) ∞ volume :=
    hd.memLp_of_hasCompactSupport (h.compact.fderiv_apply ℝ _)
  have hD : MemLp D 2 volume := hψ'.smul hh.h1.1
  have hi := hD.integrable_norm_pow (p := 2) (by decide)
  have hw := (h.h1.2 a).1.integrable_norm_pow (p := 2) (by decide)
  have hk := kappaConst_pos d
  have he : (∫ s, ‖D s‖^2) ≤ kappaConst d * η := by
    refine le_trans ?_ (mul_le_of_le_one_right (mul_pos hk hη).le hh.mass)
    rw [← integral_const_mul]
    apply integral_mono hi ((mass_int hh.h1).const_mul _)
    intro s
    dsimp only [D]
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right (h.deriv a s) (sq_nonneg _)
  have he' : (∫ s, ‖w a s‖^2) ≤ kappaConst d * η := by
    refine le_trans ?_ h.slow
    exact integral_mono hw (slope_int h.h1) fun s =>
      Finset.single_le_sum (f := fun i => ‖w i s‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  let V : Wave d := hG.toLp G
  have hv : ⇑V =ᵐ[volume] G := hG.coeFn_toLp
  have hv' : ∀ᵐ s ∂volume, s ∉ B → V s = 0 := by
    filter_upwards [hv] with s hs
    intro hm
    have hz : ψ s = 0 := Classical.byContradiction fun hn => hm (h.inside hn)
    simp [hs,G,hz]
  obtain ⟨c,hc,hc'⟩ := hh.deriv
  have ht := grad_small hf hp hl a hc hv' h.bound (by
    filter_upwards [hv,hc' a] with s hs ht
    rw [hs,ht])
  obtain ⟨R,hR⟩ := h.compact.isCompact.isBounded.subset_ball (0 : Space d)
  have hr : ∀ᵐ s ∂volume, R ≤ ‖s‖ → cut ψ f s - u s = 0 := by
    filter_upwards with s
    intro hs
    have hn : s ∉ tsupport ψ := fun hz => hs.not_gt (by
      simpa only [Metric.mem_ball,dist_zero_right] using hR hz)
    rw [cut,← h.equals s,image_eq_zero_of_notMem_tsupport hn,zero_smul,zero_smul,sub_zero]
  have hb := band_control (h.trim hh) h.h1 hr a (v := V)
  have hsum : (∫ s, ‖cutGrad ψ f g a s - w a s - V s‖^2) ≤ 4*kappaConst d*η := by
    have heq : (fun s => ‖cutGrad ψ f g a s - w a s - V s‖^2) =ᵐ[volume]
        fun s => ‖D s - w a s‖^2 := by
      filter_upwards [hv] with s hs
      rw [hs,show cutGrad ψ f g a s = G s + D s from rfl]
      congr 2
      abel
    rw [integral_congr_ae heq]
    have hsub : (∫ s, ‖D s - w a s‖^2) ≤ ∫ s, 2*‖D s‖^2 + 2*‖w a s‖^2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hi.const_mul _).add (hw.const_mul _)) (Eventually.of_forall fun s => ?_)
      simpa [sub_eq_add_neg] using two_norm (D s) (-w a s)
    rw [integral_add (hi.const_mul _) (hw.const_mul _),integral_const_mul,integral_const_mul] at hsub
    linarith only [hsub,he,he']
  have hb' : bandMass V ≤ 14*kappaConst d*η := by
    linarith only [hb,hsum,mul_le_mul_of_nonneg_left (h.trim_loss hh) hk.le]
  have hfinal : (∫ s, ‖cutGrad ψ f g a s‖^2) ≤ ∫ s, 2*‖G s‖^2 + 2*‖D s‖^2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((hG.integrable_norm_pow (p := 2) (by decide)).const_mul _).add (hi.const_mul _))
      (Eventually.of_forall fun s => two_norm (G s) (D s))
  rw [integral_add ((hG.integrable_norm_pow (p := 2) (by decide)).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,← wave_norm hv] at hfinal
  unfold gradError
  linarith only [hfinal,he,ht,Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb' hk.le)]

end RoundDrop.SpectralWindow
