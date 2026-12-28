-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceOld
public import RoundDrop.Multiplier
public import HubbardRegion.Touch.Rotate

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped Classical

variable {K : NNReal} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
  {u : Space d → ℝ} {M : Space d → Line}

def diff (M : Space d → Line) (a : Fin d.toNat) (x : Space d) :=
  fderiv ℝ M x (axis a)

lemma diff_bound (h : LipschitzWith K M) (a : Fin d.toNat) (x : Space d) :
    ‖diff M a x‖ ≤ K := by
  refine ((fderiv ℝ M x).le_opNorm (axis a)).trans ?_
  simpa [axis] using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h

lemma diff_meas (M : Space d → Line) (a : Fin d.toNat) :
    AEStronglyMeasurable (diff M a) volume := by
  have : CompleteSpace Line := FiniteDimensional.complete ℝ Line
  have h : Continuous (fun L : Space d →L[ℝ] Line => L (axis a)) :=
    continuous_id.clm_apply continuous_const
  exact (h.measurable.comp (measurable_fderiv ℝ M)).aestronglyMeasurable

lemma scalar_weak (hf : H1 (whole d) f g) (hu : LipschitzWith K u)
    (hb : ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C) (a : Fin d.toNat) :
    WeakPartial (axis a) (fun x => u x • f x)
      (fun x => u x • g a x + dAxis a u x • f x) := by
  obtain ⟨C,hC⟩ := hb
  have hm : MemLp u ⊤ volume :=
    memLp_top_of_bound hu.continuous.aestronglyMeasurable C (Eventually.of_forall hC)
  have h₁ : MemLp f 2 volume := hf.1
  have h₂ : MemLp (g a) 2 volume := (hf.2 a).1
  have h₃ : MemLp (fun x => u x • f x) 2 volume := hm.smul h₁
  have h₄ : MemLp (fun x => u x • g a x + dAxis a u x • f x) 2 volume :=
    (show MemLp (u • g a) 2 volume from hm.smul h₂).add ((dAxis_bounded hu a).smul h₁)
  exact ⟨h₃.locallyIntegrable one_le_two,h₄.locallyIntegrable one_le_two,distributional_mul hu hf a⟩

lemma weak_sum {ι : Type} {s : Finset ι} {a : Space d} {v w : ι → Space d → Spinor}
    (h : ∀ i, WeakPartial a (v i) (w i)) :
    WeakPartial a (fun x => ∑ i ∈ s, v i x) (fun x => ∑ i ∈ s, w i x) := by
  induction s using Finset.induction_on with
  | empty => simp [WeakPartial,continuous_const.locallyIntegrable]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Ortho.weak_add (h i) ih

lemma product_weak (hf : H1 (whole d) f g) (h : LipschitzWith K M)
    (hb : ∀ x, ‖M x‖ ≤ 1) (a : Fin d.toNat) :
    WeakPartial (axis a) (fun x => M x (f x))
      (fun x => M x (g a x) + diff M a x (f x)) := by
  let B := Module.finBasis ℝ Line
  let l := fun i => (B.coord i).toContinuousLinearMap
  let t (i) := l i ∘ M
  have he (A : Line) (v : Spinor) : ∑ i, (l i A) • B i v = A v := by
    have heq : (∑ i, l i A • B i) = A := B.sum_repr A
    simpa only [sum_apply,smul_apply] using congrArg (fun L : Line => L v) heq
  have hw (i) : WeakPartial (axis (d := d) a) (fun x => t i x • B i (f x))
      (fun x => t i x • B i (g a x) + dAxis a (t i) x • B i (f x)) := by
    have hi : H1 (whole d) (B i ∘ f) (fun k => B i ∘ g k) :=
      ⟨(B i).comp_memLp' hf.1,fun k =>
        ⟨(B i).comp_memLp' (hf.2 k).1,Touch.weak_map (B i) (hf.2 k).2⟩⟩
    refine scalar_weak hi ((l i).lipschitzWith.comp h) ⟨‖l i‖,fun x => ?_⟩ a
    exact ((l i).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb x))
  refine Touch.weak_congr (weak_sum (s := Finset.univ) hw)
    (Eventually.of_forall fun x => he (M x) (f x)) ?_
  filter_upwards [h.ae_differentiableAt] with x hx
  have hd (i) : dAxis a (t i) x = l i (diff M a x) := by
    unfold dAxis t diff
    rw [fderiv_comp x (l i).differentiableAt hx,ContinuousLinearMap.fderiv]
    rfl
  rw [Finset.sum_add_distrib]
  simp only [hd,t,Function.comp_apply,he]

omit [CompleteSpace E] in
lemma comp_mem {A : Space d → Row E} (ha : MemLp A 2 volume)
    (hm : AEStronglyMeasurable M volume) {C : ℝ} (hb : ∀ x, ‖M x‖ ≤ C) :
    MemLp (fun x => (M x).comp (A x)) 2 volume := by
  have hc : Continuous (fun p : Line × Row E => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  refine (ha.norm.const_smul C).mono
    (hc.comp_aestronglyMeasurable (hm.prodMk ha.aestronglyMeasurable)) ?_
  filter_upwards with x
  change ‖(M x).comp (A x)‖ ≤ ‖C • ‖A x‖‖
  rw [norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (norm_nonneg _)]
  exact ((M x).opNorm_comp_le (A x)).trans
    (mul_le_mul_of_nonneg_right ((hb x).trans (le_abs_self _)) (norm_nonneg _))

namespace Frame

def modify (F : Frame d E) (M : Space d → Line) : Frame d E where
  A x := (M x).comp (F.A x)
  D a x := (M x).comp (F.D a x) + (diff M a x).comp (F.A x)
  n := F.n

variable {F : Frame d E}

omit [CompleteSpace E] in
lemma Sobolev.modify (hf : F.Sobolev) (h : LipschitzWith K M) (hb : ∀ x, ‖M x‖ ≤ 1) :
    (F.modify M).Sobolev := by
  have h₁ := comp_mem hf.val h.continuous.aestronglyMeasurable hb
  have h₂ (a) : MemLp ((F.modify M).D a) 2 volume :=
    (comp_mem (hf.grad a) h.continuous.aestronglyMeasurable hb).add
      (comp_mem hf.val (diff_meas M a) (diff_bound h a))
  refine ⟨h₁,h₂,fun c => ⟨row_eval h₁ c,fun a => ⟨row_eval (h₂ a) c,?_⟩⟩⟩
  exact product_weak (hf.weak c) h hb a

end Frame
end RoundDrop.Splice
