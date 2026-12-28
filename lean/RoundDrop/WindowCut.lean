-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowBumps
public import RoundDrop.WindowEnvelopes
public import HubbardRegion.Existence.Cut

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ} {F : Tuple d j} {B : Set (Space d)} {p : Direction}
  {b : Space d → ℝ} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
  {M δ η : ℝ}

/-- One bounded section of the actual line on a sea ball. Only the
integrated gradient and the loss of mass in the limiting spin direction
need to be small there. -/
structure SectionOn (F : Tuple d j) (B : Set (Space d)) (p : Direction) (η : ℝ)
    (f : Space d → Spinor) (g : Fin d.toNat → Space d → Spinor) : Prop where
  h1 : H1 (whole d) f g
  aligned : ∀ᵐ s ∂volume, project F s (f s) = f s
  bounded : ∀ᵐ s ∂volume, ‖f s‖ ≤ 1
  gradient : (∫ s in B, slope g s) ≤ η
  loss : (∫ s in B, 1 - ‖pauliProject p (f s)‖^2) ≤ η

def cut (b : Space d → ℝ) (f : Space d → Spinor) (s : Space d) := b s • f s

def cutGrad (b : Space d → ℝ) (f : Space d → Spinor) (g : Fin d.toNat → Space d → Spinor)
    (a : Fin d.toNat) (s : Space d) :=
  b s • g a s + fderiv ℝ b s (axis a) • f s

lemma cut_h1 (hb : Bump B δ M b) (hf : H1 (whole d) f g) :
    H1 (whole d) (cut b f) (cutGrad b f g) := by
  have h (a : Fin d.toNat) := Cutoff.smooth_product (v := axis a) (g := g a)
    hf.1 (hf.2 a).1 (hf.2 a).2 hb.smooth hb.compact
  exact ⟨(h (firstAxis d)).1,fun a => (h a).2⟩

lemma slope_int (hf : H1 (whole d) f g) : Integrable (slope g) volume :=
  integrable_finsetSum _ fun a _ => (hf.2 a).1.integrable_norm_pow (p := 2) (by decide)

lemma mass_int (hf : H1 (whole d) f g) : Integrable (fun s => ‖f s‖^2) volume :=
  hf.1.integrable_norm_pow (p := 2) (by decide)

lemma pol_int (hf : H1 (whole d) f g) (p : Direction) :
    Integrable (fun s => ‖pauliProject p (f s)‖^2) volume :=
  ((pol p).comp_memLp' hf.1).integrable_norm_pow (p := 2) (by decide)

lemma proj_norm_le (hp : ‖p‖ = 1) (v : Spinor) : ‖pauliProject p v‖ ≤ ‖v‖ :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (Pieces.pauli_contract p hp v))
    (norm_nonneg _)

lemma square_int {u : Space d → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun s => u s ^ 2) volume := by
  have h : MemLp u 2 volume := hu.memLp_of_hasCompactSupport hc
  simpa only [Real.norm_eq_abs,sq_abs] using h.integrable_norm_pow (p := 2) (by decide)

set_option maxHeartbeats 600000 in
lemma cut_spin (hb : Bump B δ M b) (hp : ‖p‖ = 1)
    (hB : MeasurableSet B) (hfin : volume B ≠ ⊤)
    (h : SectionOn F B p η f g) :
    M - η ≤ (∫ s, ‖pauliProject p (cut b f s)‖^2) ∧
    (∫ s, ‖pauliProject p (cut b f s)‖^2) ≤ (∫ s, ‖cut b f s‖^2) ∧
    (∫ s, ‖cut b f s‖^2) ≤ M := by
  have hc := cut_h1 hb h.h1
  have hi := square_int hb.smooth.continuous hb.compact
  have ht : IntegrableOn (fun s => 1 - ‖pauliProject p (f s)‖^2) B volume :=
    (integrableOn_const (C := (1:ℝ)) hfin).sub (pol_int h.h1 p).integrableOn
  refine ⟨?_,integral_mono (pol_int hc p) (mass_int hc)
    (fun s => pow_le_pow_left₀ (norm_nonneg _) (proj_norm_le hp _) _),?_⟩
  · rw [sub_le_comm,← hb.mass,← integral_sub hi (pol_int hc p)]
    refine le_trans ?_ h.loss
    rw [← integral_indicator hB]
    apply integral_mono_ae (hi.sub (pol_int hc p)) ((integrable_indicator_iff hB).mpr ht)
    filter_upwards [h.bounded] with s hs
    simp only [Pi.sub_apply]
    by_cases hm : s ∈ B
    · rw [Set.indicator_of_mem hm]
      have he : ‖pauliProject p (cut b f s)‖^2 = b s ^2 * ‖pauliProject p (f s)‖^2 := by
        change ‖pol p (b s • f s)‖^2 = _
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,norm_smul,mul_pow,
          RCLike.ofReal_eq_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs]
        rfl
      have h₁ := pow_le_one₀ (norm_nonneg _) ((proj_norm_le hp _).trans hs) (n := 2)
      have h₂ : b s ^2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) (hb.small s) (n := 2)
      rw [he]
      linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    · have hz : b s = 0 := not_not.mp (fun hn => hm (hb.inside hn))
      rw [Set.indicator_of_notMem hm,hz]
      exact sub_nonpos.mpr (by simp)
  · rw [← hb.mass]
    apply integral_mono_ae (mass_int hc) hi
    filter_upwards [h.bounded] with s hs
    rw [cut,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)

set_option maxHeartbeats 600000 in
lemma cut_cost (hb : Bump B δ M b) (hB : MeasurableSet B) (h : SectionOn F B p η f g) :
    (∫ s, slope (cutGrad b f g) s) ≤ 2 * η + 2 * (δ*M) := by
  have hi : Integrable (bumpSlope b) volume := by
    refine integrable_finsetSum _ fun a _ => ?_
    have hc := (hb.smooth.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := axis (d := d) a))
    exact square_int hc (hb.compact.fderiv_apply ℝ (axis (d := d) a))
  have hj := (slope_int h.h1).indicator hB
  calc
    _ ≤ ∫ s, 2 * B.indicator (slope g) s + 2 * bumpSlope b s := by
      apply integral_mono_ae (slope_int (cut_h1 hb h.h1)) ((hj.const_mul _).add (hi.const_mul _))
      filter_upwards [h.bounded] with s hs
      have he : b s ^ 2 * slope g s ≤ B.indicator (slope g) s := by
        by_cases hm : s ∈ B
        · rw [Set.indicator_of_mem hm]
          exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (by simpa using pow_le_one₀ (abs_nonneg _) (hb.small s) (n := 2))
        · have hz : b s = 0 := not_not.mp (fun hn => hm (hb.inside hn))
          simp [hz,hm]
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
      simp only [slope,bumpSlope,Finset.mul_sum,← Finset.sum_add_distrib,cutGrad]
      refine Finset.sum_le_sum fun a _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      rw [norm_smul,norm_smul]
      let D := fderiv ℝ b s (axis (d := d) a)
      have hd : (‖D‖ * ‖f s‖)^2 ≤ D^2 := by
        rw [mul_pow,Real.norm_eq_abs,sq_abs]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)
      have hb' : ‖b s‖^2 = b s ^2 := by simp
      linarith only [hd,congrArg (fun r => r * ‖g a s‖^2) hb',
        sq_nonneg (‖b s‖ * ‖g a s‖ - ‖D‖ * ‖f s‖)]
    _ ≤ _ := by
      rw [integral_add (hj.const_mul _) (hi.const_mul _),integral_const_mul,
        integral_const_mul,integral_indicator hB]
      linarith only [h.gradient,hb.slow]

end RoundDrop.SpectralWindow
