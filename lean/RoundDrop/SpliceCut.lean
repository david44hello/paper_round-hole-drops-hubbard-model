-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceProduct
public import RoundDrop.SpliceLayer

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped Classical

def localLine (u : Orbitals d) (x : Space d) : Line :=
  if x ∈ u.occupied then line (u.spin x) else 0

lemma localLine_apply (u : Orbitals d) (x : Space d) (v : Spinor) :
    localLine u x v = u.P x v := by
  unfold localLine Orbitals.P
  split <;> rfl

lemma sq_pos (A : Row E) : 0 ≤ sq A := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq_zero : sq (0 : Row E) = 0 := by simp [sq]

lemma sq_smul (a : ℝ) (A : Row E) : sq (a • A) = a^2 * sq A := by
  have he (z : Spinor) : (a • A).adjoint z = a • A.adjoint z := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right,smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ) _ (A v),
      RCLike.real_smul_eq_coe_smul (K := ℂ) _ (A.adjoint z),inner_smul_left,inner_smul_right,
      RCLike.conj_ofReal,ContinuousLinearMap.adjoint_inner_right]
  simp only [sq,he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

namespace Frame

def cut (F : Frame d E) (φ : Space d → ℝ) : Frame d E where
  A x := φ x • F.A x
  D a x := φ x • F.D a x + dAxis a φ x • F.A x
  n := F.n

variable {φ : Space d → ℝ} {K : NNReal} {F : Frame d E}

lemma scalar_mem {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Space d → V} (h : MemLp φ ⊤ volume) (hf : MemLp f 2 volume) :
    MemLp (fun x => φ x • f x) 2 volume := h.smul hf

omit [CompleteSpace E] in
lemma cut_weak (hf : F.Sobolev) (h : LipschitzWith K φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) (c : E) (a : Fin d.toNat) :
    WeakPartial (axis (d := d) a) (fun x => (F.cut φ).A x c)
      (fun x => (F.cut φ).D a x c) := by
  simp only [Frame.cut,smul_apply,add_apply]
  exact scalar_weak (hf.weak c) h ⟨1,hb⟩ a

omit [CompleteSpace E] in
lemma Sobolev.cut (hf : F.Sobolev) (h : LipschitzWith K φ)
    (hr : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1) : (F.cut φ).Sobolev := by
  have hb (x) : ‖φ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hr x).1]
    exact (hr x).2
  have hm : MemLp φ ⊤ volume :=
    memLp_top_of_bound h.continuous.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have h₁ : MemLp (F.cut φ).A 2 volume := scalar_mem hm hf.val
  have h₂ (a) : MemLp ((F.cut φ).D a) 2 volume :=
    (scalar_mem hm (hf.grad a)).add (scalar_mem (dAxis_bounded h a) hf.val)
  exact ⟨h₁,h₂,fun c => ⟨row_eval h₁ c,fun a => ⟨row_eval (h₂ a) c,cut_weak hf h hb c a⟩⟩⟩

lemma cut_rho (F : Frame d E) (φ : Space d → ℝ) (x : Space d) :
    (F.cut φ).rho x = φ x^2 * F.rho x := sq_smul _ _

end Frame

variable {u : Orbitals d} {φ : Space d → ℝ}

def charge (hu : u.IsState) (φ : Space d → ℝ) (x : Space d) :=
  (∑ a, costSq d (localLine u x) (((source hu u.spin).cut φ).D a x)) -
    kappaConst d * (φ x^2 * u.rho x) + aCost d * φ x^2 * u.occupied.indicator (fun _ => 1) x

lemma cut_columns (hu : u.IsState) (φ : Space d → ℝ) :
    ∀ᵐ x ∂volume, ∀ a i,
      ((source hu u.spin).cut φ).D a x (standard.vec i) =
        amp u i • (dAxis a φ x • u.G i x + φ x • u.grad i a x) := by
  filter_upwards [(old hu).val.single,ae_all_iff.mpr (fun a => ((old hu).grad a).single)]
    with x hx hg a i
  change φ x • rows ((old hu).g a) x (axisC i) +
    dAxis a φ x • rows (old hu).f x (axisC i) = _
  rw [hx,hg]
  simp only [old,smul_add]
  rw [smul_comm (amp u i) (dAxis a φ x),smul_comm (amp u i) (φ x),add_comm]

lemma cutoff_eq (hu : u.IsState) (φ : Space d → ℝ) :
    u.cutoffEnergy φ = ∫ x, charge hu φ x := by
  apply integral_congr_ae
  filter_upwards [cut_columns hu φ] with x hx
  have he := hasSum_sum (s := Finset.univ) (fun a _ =>
    row_terms d standard (localLine u x) (((source hu u.spin).cut φ).D a x))
  rw [charge,← he.tsum_eq]
  congr 2
  · apply tsum_congr
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hx,amp_term hu]
    simp only [term,localLine_apply]
  ring

def edited (hu : u.IsState) (φ : Space d → ℝ) (M : Space d → Line) :=
  ((source hu u.spin).cut φ).modify M

variable {M : Space d → Line} {K L : NNReal}

lemma edited_form (hu : u.IsState) (h : LipschitzWith K φ)
    (hr : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1)
    (hm : LipschitzWith L M) (hb : ∀ x, ‖M x‖ ≤ 1)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    ‖response (edited hu φ M).A v‖^2 =
      u.gammaForm (fun x => φ x • (M x).adjoint (v x)) := by
  have hh := ((source_sobolev hu u.spin).cut h hr).modify hm hb
  have ha : Continuous (fun p : Line × Spinor => p.1.adjoint p.2) :=
    (ContinuousLinearMap.adjoint.continuous.comp continuous_fst).clm_apply continuous_snd
  have hi : MemLp (fun x => φ x • (M x).adjoint (v x)) 2 volume := by
    refine hv.mono (h.continuous.aestronglyMeasurable.smul (ha.comp_aestronglyMeasurable
      (hm.continuous.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))) ?_
    filter_upwards with x
    rw [norm_smul,Real.norm_of_nonneg (hr x).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hr x).2).trans ?_
    simpa using ((M x).adjoint.le_opNorm (v x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hb x))
  rw [← source_form hu u.spin hi]
  congr 2
  apply ext_inner_left ℂ
  intro c
  rw [edited,response_pair hh.val hv,response_pair (source_sobolev hu u.spin).val hi]
  apply integral_congr_ae
  filter_upwards with x
  change ⟪M x (φ x • (source hu u.spin).A x c),v x⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right,
    RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left,inner_smul_right,RCLike.conj_ofReal]

end RoundDrop.Splice
