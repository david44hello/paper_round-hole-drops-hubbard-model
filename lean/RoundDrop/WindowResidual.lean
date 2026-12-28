-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowMoments

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Ortho
variable {d : Dim} {j : ℕ} {F : Tuple d j}
  {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}

def edge (d : Dim) := Real.sqrt (kappaConst d) • axis (firstAxis d)

lemma carrier_apply (x : Wave d) (a : Fin d.toNat) :
    (carrier d x a).fst = phaseRate (edge d) a • x ∧ (carrier d x a).snd = 0 := by
  by_cases ha : a = firstAxis d
  · subst a
    simp [carrier,WithLp.fst,WithLp.snd,phaseRate,edge,axis,frequency]
  · simp [carrier,ha,phaseRate,edge,axis]

lemma form_le (hf : Competitor (whole d) F) :
    ∀ᵐ s ∂volume, ∀ v : Spinor,
      ‖project F s v‖^2 + alpha d * ‖v - project F s v‖^2 ≤ ‖v‖^2 := by
  filter_upwards [hf.1.2.2] with s hs
  intro v
  have hid : project F s (project F s v) = project F s v := by
    by_cases hm : s ∈ phase F
    · obtain ⟨w,hw⟩ := hs
      obtain ⟨u,hu,hl⟩ := line_unit hm hw
      rw [projected_unit hm hu hl,projected_unit hm hu hl,inner_smul_right,
        inner_self_eq_norm_sq_to_K,hu]
      simp
    · simp [project,zero_off_phase F hm]
  have h : ⟪v,project F s v⟫_ℂ = ⟪project F s v,project F s v⟫_ℂ := by
    rw [proj_inner F s v (project F s v),hid]
  have h' := norm_sub_sq (𝕜 := ℂ) v (project F s v)
  rw [h,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,RCLike.re_to_complex,Complex.ofReal_re] at h'
  linarith only [h',mul_le_mul_of_nonneg_right (alpha_le_one d) (sq_nonneg ‖v - project F s v‖)]

/-- The weighted graph residual is bounded by the ordinary H¹ residual
at the edge. The parallel derivative of the carrier has no normal cost. -/
lemma graph_error (hf : Competitor (whole d) F) (hg : H1 (whole d) f g)
    (ha : ∀ᵐ s ∂volume, project F s (f s) = f s) :
    ‖derivatives hf hg - carrier d (hg.1.toLp f)‖^2 ≤ ∫ s, errorAt (edge d) f g s := by
  let x : Wave d := hg.1.toLp f
  let y := derivatives hf hg - carrier d x
  let r (a : Fin d.toNat) (s : Space d) := g a s - phaseRate (edge d) a • f s
  have hx : ⇑x =ᵐ[volume] f := hg.1.coeFn_toLp
  have hr (a s) (hs : project F s (f s) = f s) :
      project F s (r a s) = project F s (g a s) - phaseRate (edge d) a • f s := by
    unfold r
    simp only [sub_eq_add_neg,← neg_one_smul ℂ (_ • f s),proj_add,proj_smul,hs]
  have hh (a : Fin d.toNat) :
      (⇑(y a).fst =ᵐ[volume] fun s => project F s (r a s)) ∧
      (⇑(y a).snd =ᵐ[volume] fun s => Real.sqrt (alpha d) • (r a s - project F s (r a s))) := by
    simp only [y,PiLp.sub_apply,WithLp.sub_fst,WithLp.sub_snd,
      (carrier_apply x a).1,(carrier_apply x a).2,sub_zero]
    constructor
    · refine (Lp.coeFn_sub _ _).trans ?_
      filter_upwards [(derivatives_spec hf hg a).1,Lp.coeFn_smul (phaseRate (edge d) a) x,
        hx,ha] with s h h' h'' hs
      rw [Pi.sub_apply,h,h',Pi.smul_apply,h'',hr a s hs]
    · filter_upwards [(derivatives_spec hf hg a).2,ha] with s h hs
      rw [h,hr a s hs]
      simp [r]
  rw [← (jet_energy y).2]
  apply integral_mono_ae (jet_energy y).1 (error_int hg _)
  filter_upwards [jet_identity hh, form_le hf] with s hs h
  rw [hs]
  exact Finset.sum_le_sum fun a _ => h (r a s)

lemma change_center (hf : H1 (whole d) f g) (q q' : Space d)
    (hn : (∫ s, ‖f s‖^2) = 1) :
    (∫ s, errorAt q' f g s) ≤ 2 * (∫ s, errorAt q f g s) + 2 * ‖q - q'‖^2 := by
  have hi := (error_int hf q).const_mul 2
  have hj := (hf.1.integrable_norm_pow (p := 2) (by decide)).const_mul (2 * ‖q-q'‖^2)
  have h (s : Space d) : errorAt q' f g s ≤
      2 * errorAt q f g s + 2 * ‖q-q'‖^2 * ‖f s‖^2 := by
    simp only [errorAt,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply,Finset.mul_sum,
      Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have he : g a s - phaseRate q' a • f s =
        (g a s - phaseRate q a • f s) + phaseRate (q-q') a • f s := by
      simp [phaseRate,sub_mul,sub_smul]
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    rw [norm_smul]
    have heq : ‖phaseRate (q-q') a‖^2 = (q a - q' a)^2 := by
      rw [phaseRate,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,sq_abs]
      simp only [PiLp.sub_apply]
    linarith only [sq_nonneg (‖g a s - phaseRate q a • f s‖ - ‖phaseRate (q-q') a‖ * ‖f s‖),
      congrArg (fun b => b * ‖f s‖^2) heq]
  have total : Integrable (fun s => 2 * errorAt q f g s + 2 * ‖q-q'‖^2 * ‖f s‖^2) volume :=
    hi.add hj
  have hh := integral_mono (error_int hf _) total h
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,hn,mul_one] at hh
  exact hh

end RoundDrop.SpectralWindow
