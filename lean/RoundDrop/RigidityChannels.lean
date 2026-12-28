-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RigidityPacket
public import RoundDrop.RigiditySpin

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform ComplexConjugate

namespace Rigidity
open Orbitals
open HubbardSurface.Sec1

variable {d : Dim} {u : Orbitals d} {p : Direction}

abbrev Mode (d : Dim) := Option (Fin d.toNat)

/-- The multiplier on a test, including the adjoint sign for a derivative. -/
def symbol : Mode d → Space d → ℂ
  | none => fun _ => 1
  | some a => fun ξ => conj (((2 * Real.pi * ξ a : ℝ) : ℂ) * Complex.I)

lemma symbol_mem (a : Mode d) : MemLp ((seaBand d).indicator (symbol a)) 2 volume := by
  apply (memLp_indicator_iff_restrict (band_measurable d _).nullMeasurableSet).mpr
  have hc : Continuous (symbol a) := by cases a <;> unfold symbol <;> fun_prop
  change MemLp (symbol a) 2 (volume.restrict (band d (kappaConst d)))
  rw [band_eq (kappaConst_pos d)]
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  exact ((hc.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

def cut (a : Mode d) : Scalar d := (symbol_mem a).toLp _

lemma cut_ae (a : Mode d) : ⇑(cut a) =ᵐ[volume] (seaBand d).indicator (symbol a) :=
  (symbol_mem a).coeFn_toLp

lemma cut_supported (a : Mode d) : ∀ᵐ ξ ∂volume, ξ ∉ seaBand d → cut a ξ = 0 := by
  filter_upwards [cut_ae a] with ξ he hx
  exact he.trans (Set.indicator_of_notMem hx _)

def target (p : Direction) : Mode d → Wave d → ℝ
  | none => seaForm p
  | some a => seaGradForm p a

def actual (u : Orbitals d) : Mode d → Wave d → ℝ
  | none => fun e => u.gammaForm e
  | some a => u.gradForm a

def both (p : Direction) (f : Scalar d) (e : Wave d) :=
  packet (spin p) f e + packet (spin (-p)) f e

lemma both_ae (hp : ‖p‖ = 1) (f : Scalar d) {e : Wave d} (he : Integrable (⇑e) volume) :
    ⇑(both p f e) =ᵐ[volume] fun ξ => f ξ • (𝓕 e : Wave d) ξ := by
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [packet_ae (spin_unit hp) f he, packet_ae (spin_unit (spin_neg hp)) f he]
    with ξ hx hy
  simp only [Pi.add_apply,hx,hy,mul_smul,← smul_add,spin,
    ← SpinFrame.baseSpinor_pauliProject hp,← SpinFrame.baseSpinor_pauliProject (spin_neg hp),
    pauli_sum]

lemma target_packet (hp : ‖p‖ = 1) (a : Mode d) {e : Wave d} (he : Integrable (⇑e) volume) :
    target p a e = ‖packet (spin p) (cut a) e‖^2 := by
  have h : target p a e = ∫ ξ in seaBand d,
      ‖symbol a ξ‖^2 * ‖pauliProject p ((𝓕 e : Wave d) ξ)‖^2 := by
    cases a <;> simp [symbol,target,seaForm,seaGradForm,seaBand,band,mul_pow]
  rw [h, ← integral_indicator (band_measurable d _), wave_norm (packet_ae (spin_unit hp) _ he)]
  apply integral_congr_ae
  filter_upwards [cut_ae a] with ξ hx
  by_cases hξ : ξ ∈ seaBand d
  · simp only [hx,Set.indicator_of_mem hξ,SpinFrame.baseSpinor_pauliProject hp,spin,norm_smul,
      norm_mul,mul_pow,mul_assoc]
  simp [hx,hξ]

def component (h : u.IsState) : Mode d → ℕ → Wave d
  | none => orb h
  | some a => fun i =>
      (show MemLp (u.grad i a) 2 volume from ((h.h1 i).2 a).1).toLp _

lemma component_ae (h : u.IsState) (a : Mode d) (i : ℕ) :
    ⇑(𝓕 (component h a i) : Wave d) =ᵐ[volume]
      fun ξ => conj (symbol a ξ) • hat h i ξ := by
  cases a with
  | none => simp [component,orb,hat,symbol]
  | some a =>
    simp only [symbol,starRingEnd_self_apply]
    exact WeakFourier.fourier_toLp_grad (h.h1 i) a

lemma component_sum (h : u.IsState) (a : Mode d) :
    Summable (fun i => u.ν i * ‖component h a i‖^2) := by
  cases a with
  | none =>
    refine h.mass_sum.congr fun i => ?_
    rcases (h.weights i).1.eq_or_lt with h0|hi
    · simp [← h0]
    have he := h.hat_mass hi
    rw [← wave_norm (v := hat h i) (by rfl),hat,Lp.norm_fourier_eq] at he
    exact (mul_one _).symm.trans (congrArg (u.ν i * ·) he.symm)
  | some a =>
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (h.weights i).1 (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left ?_ (h.weights i).1) h.grad_sum
    rw [component,WeakFourier.norm_toLp_sq]
    exact Finset.single_le_sum (f := fun b => ∫ x, ‖u.grad i b x‖^2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)

def amplitude (h : u.IsState) (a : Mode d) (e : Wave d) : Coeff :=
  ⟨fun i => (Real.sqrt (u.ν i) : ℂ) * ⟪component h a i,e⟫_ℂ, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,Real.sq_sqrt (h.weights _).1]
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (h.weights i).1 (sq_nonneg _))
      (fun i => ?_) ((component_sum h a).mul_right (‖e‖^2))
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _) (h.weights i).1⟩

lemma amplitude_sq (h : u.IsState) (a : Mode d) (e : Wave d) :
    actual u a e = ‖amplitude h a e‖^2 := by
  cases a with
  | none => exact (analyze_sq h e).symm
  | some a =>
    rw [coeff_sq]
    apply tsum_congr
    intro i
    change u.ν i * ‖∫ x, ⟪u.grad i a x,e x⟫_ℂ‖^2 =
      ‖(Real.sqrt (u.ν i) : ℂ) * ⟪component h (some a) i,e⟫_ℂ‖^2
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (h.weights i).1,
      L2.inner_def]
    congr 3
    apply integral_congr_ae
    filter_upwards [(show MemLp (u.grad i a) 2 volume from ((h.h1 i).2 a).1).coeFn_toLp]
      with x hx
    simp only [component,hx]

end Rigidity
end RoundDrop
