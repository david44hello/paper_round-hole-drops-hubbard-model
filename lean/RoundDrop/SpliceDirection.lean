-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceProfiles

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open HubbardSurface.Sec1
open scoped Classical
variable {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d} {w : ℝ}
  {G : Frame d Coeff} {K : NNReal}

open SpinFrame HubbardRegion.Pieces

def chooseLine (p : Direction) (v : Spinor) :=
  if v = 0 then p else bloch (normalizeSpinor v)

lemma choose_norm {p : Direction} (hp : ‖p‖ = 1) (v : Spinor) :
    ‖chooseLine p v‖ = 1 := by
  unfold chooseLine
  split
  · exact hp
  · next h => exact bloch_norm _ (norm_normalizeSpinor h)

lemma choose_fixes (p : Direction) (v : Spinor) :
    line (chooseLine p v) v = v := by
  by_cases hv : v = 0
  · simp [hv]
  have hn := norm_normalizeSpinor hv
  rw [chooseLine,ite_eq_right hv]
  have he : pauliProject (bloch (normalizeSpinor v)) (normalizeSpinor v) = normalizeSpinor v := by
    rw [bloch_project _ hn,inner_self_eq_norm_sq_to_K,hn]
    simp
  have ht := congrArg (fun z : Spinor => ‖v‖ • z) he
  rw [← pauliProject_real_smul,smul_normalizeSpinor] at ht
  exact ht

lemma choose_unique {q : Direction} (hq : ‖q‖ = 1) (p : Direction) {v : Spinor}
    (hv : v ≠ 0) (h : line q v = v) : chooseLine p v = q := by
  rw [chooseLine,ite_eq_right hv]
  apply bloch_eq_of_pauliProject_eq_self hq (norm_normalizeSpinor hv)
  rw [pauliProject_normalizeSpinor]
  change ‖v‖⁻¹ • line q v = _
  rw [h]
  rfl

lemma base_meas : Measurable baseSpinor := by
  have hn : Measurable normalizeSpinor :=
    measurable_norm.inv.smul measurable_id
  have h (v : Spinor) : Measurable (fun n : Direction => pauliProject n v) :=
    (contDiff_pauliProject_left (k := 1) v).continuous.measurable
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    (hn.comp (h SpinFrame.spinUp)) (hn.comp (h SpinFrame.spinDown))

lemma choose_meas (p : Direction) : Measurable (chooseLine p) := by
  have hn : Measurable normalizeSpinor := measurable_norm.inv.smul measurable_id
  exact Measurable.ite (measurableSet_singleton (0:Spinor)) measurable_const
    (Smooth.bloch_smooth.continuous.measurable.comp hn)

def common (p : Direction) (t : ℝ) (b : Spinor) (A : Line) (m : Direction) : Direction :=
  if t ≠ 0 then p else if b ≠ 0 then chooseLine p b else chooseLine p (A (baseSpinor m))

lemma common_norm {p : Direction} (hp : ‖p‖ = 1) (t : ℝ) (b : Spinor) (A : Line) (m : Direction) :
    ‖common p t b A m‖ = 1 := by
  unfold common
  split
  · exact hp
  split <;> exact choose_norm hp _

lemma common_meas (hu : u.IsState) (p : Direction) {ψ : Space d → ℝ}
    (hψ : Continuous ψ) {b : Space d → Spinor} (hb : Continuous b) {M : Space d → Line}
    (hm : Continuous M) :
    AEStronglyMeasurable (fun x => common p (ψ x) (b x) (M x) (u.magnet x)) volume := by
  have ha : AEMeasurable (fun x => M x (baseSpinor (u.magnet x))) volume :=
    (continuous_fst.clm_apply continuous_snd : Continuous (fun z : Line × Spinor => z.1 z.2))
      |>.measurable.comp_aemeasurable
        (hm.aemeasurable.prodMk (base_meas.comp_aemeasurable hu.measurable.aemeasurable))
  have h₁ : MeasurableSet {x | ψ x ≠ 0} :=
    (isClosed_eq hψ continuous_const).isOpen_compl.measurableSet
  have h₂ : MeasurableSet {x | b x ≠ 0} :=
    (isClosed_eq hb continuous_const).isOpen_compl.measurableSet
  have h₃ := AEStronglyMeasurable.piecewise h₂.nullMeasurableSet
    ((choose_meas p).comp hb.measurable).aestronglyMeasurable.restrict
    ((choose_meas p).comp_aemeasurable ha).aestronglyMeasurable.restrict
  have h₄ := AEStronglyMeasurable.piecewise h₁.nullMeasurableSet
    (aestronglyMeasurable_const (b := p)) h₃.restrict
  refine h₄.congr (Eventually.of_forall fun x => ?_)
  simp only [Set.piecewise,Set.mem_ofPred_eq,common,Function.comp_apply]

lemma common_old (u : Orbitals d) (p : Direction) {x : Space d}
    (hu : x ∈ u.occupied → ‖u.spin x‖ = 1) (A : Line) (v : Spinor) :
    line (chooseLine p (A (baseSpinor (u.magnet x)))) (A (u.P x v)) = A (u.P x v) := by
  by_cases h : x ∈ u.occupied
  · rw [Orbitals.P,ite_eq_left h,Orbitals.magnet,Set.indicator_of_mem h,
      baseSpinor_pauliProject (hu h),map_smul,map_smul,choose_fixes]
  simp [Orbitals.P,h]

lemma product_lip {r : Space d → Spinor} {a : Space d → ℝ}
    (ha : ∃ K, LipschitzWith K a) (hr : ∃ K, LipschitzWith K r)
    (ha' : ∀ x, a x ∈ Set.Icc (0:ℝ) 1) (hr' : ∀ x, ‖r x‖ ≤ 1) :
    ∃ K, LipschitzWith K (fun x => a x • r x) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨R,hR⟩ := hr
  refine ⟨A+R,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  apply (dist_triangle _ (a y • r x) _).trans
  rw [dist_eq_norm,dist_eq_norm (a y • r x),← sub_smul,← smul_sub,norm_smul,norm_smul,
    Real.norm_of_nonneg (ha' y).1,NNReal.coe_add,add_mul]
  exact add_le_add
    ((mul_le_of_le_one_right (norm_nonneg _) (hr' x)).trans
      (by rw [← dist_eq_norm]; exact hA.dist_le_mul x y))
    ((mul_le_of_le_one_left (norm_nonneg _) (ha' y).2).trans
      (by rw [← dist_eq_norm]; exact hR.dist_le_mul x y))

end RoundDrop.Splice
