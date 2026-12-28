-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalRayleigh

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho
open Wave
open scoped ComplexConjugate

variable {d : Dim} {j m : ℕ} {F : Tuple d j} {G : Tuple d m}

/-- Weak eigenvalue equation on the entire original form domain. -/
def Eigen (c : ℝ) (u : Wave F) : Prop := ∀ w : Wave F, residual c u w = 0

/-- Remove finitely many orthogonality conditions one at a time, using
the eigenvalue equations already obtained for the preceding vectors. -/
lemma eigen_of_perp (hf : SobolevTuple (whole d) F) {hg : Frame F G}
    {c : ℝ} {u : Wave F} (hu : Perp hg u)
    (he : ∀ i, ∃ b, Eigen b (hg.wave i))
    (hp : ∀ w, Perp hg w → residual c u w = 0) : Eigen c u := by
  have hzero (i) : residual c u (hg.wave i) = 0 := by
    obtain ⟨b,hb⟩ := he i
    have h := hb u
    rw [Wave.residual,hu i,mul_zero,sub_zero] at h
    rw [← residual_conj,Wave.residual,h,hu i,mul_zero,sub_zero,map_zero]
  have claim (I : Finset (Fin m)) : ∀ w : Wave F, (∀ i, i ∉ I → mass (hg.wave i) w = 0) →
      residual c u w = 0 := by
    induction I using Finset.induction_on with
    | empty => exact fun w hw => hp w (fun i => hw i (Finset.notMem_empty _))
    | @insert i I _ ih =>
      intro w hw
      let z := -mass (hg.wave i) w
      have h : ∀ k, k ∉ I → mass (hg.wave k) (w.add ((hg.wave i).scale z)) = 0 := by
        intro k hk
        rw [mass_add,mass_scale,hg.mass_wave]
        by_cases hki : k = i
        · subst k
          simp [z]
        rw [ite_eq_right hki,mul_zero,add_zero]
        exact hw k (by simp [hki,hk])
      simpa only [residual_add hf,residual_scale,hzero,mul_zero,add_zero] using ih _ h
  exact fun w => claim Finset.univ w (by simp)

lemma first_eigen {T : Tuple d (m+1)} (hf : Competitor (whole d) F) (hj : 1 ≤ j)
    (ht : Optimal F T) (hg : Optimal F (rest T)) (he : ∀ i, ∃ b, Eigen b (hg.1.wave i)) :
    Eigen (levels F m) (ht.1.wave 0) := by
  have hp : Perp hg.1 (ht.1.wave 0) := by
    intro i
    change mass (ht.1.wave i.succ) (ht.1.wave 0) = _
    rw [ht.1.mass_wave,ite_eq_right (Fin.succ_ne_zero i)]
  have hcost : orbitalCost F (T.grad 0) = levels F m := by
    have h := split_first hf.1 ht.1
    rw [ht.2,hg.2] at h
    exact eq_sub_iff_add_eq.mpr h.symm
  have hz : residual (levels F m) (ht.1.wave 0) (ht.1.wave 0) = 0 := by
    rw [Wave.residual,form_self,ht.1.mass_wave,ite_eq_left rfl,mul_one]
    exact sub_eq_zero.mpr (congrArg Complex.ofReal hcost)
  exact eigen_of_perp hf.1.1 hp he (fun _ hw => residual_zero hf hj hg hp hw hz)

/-- Every vector of a nested optimal sequence satisfies the weak equation,
including those above the occupation number. -/
theorem OptimalSequence.eigen {U : ∀ n, Tuple d n} (h : OptimalSequence F U)
    (hf : Competitor (whole d) F) (hj : 1 ≤ j) (m : ℕ) :
    ∀ i : Fin m, Eigen (levels F i.rev.val) ((h.optimal m).1.wave i) := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    have hs : ∃ hg : Optimal F (rest (U (m+1))),
        ∀ i : Fin m, Eigen (levels F i.rev.val) (hg.1.wave i) := by
      rw [h.previous]
      exact ⟨h.optimal m, ih⟩
    obtain ⟨hg,he⟩ := hs
    intro i
    cases i using Fin.cases with
    | zero => exact first_eigen hf hj (h.optimal _) hg (fun i => ⟨_,he i⟩)
    | succ i =>
      rw [Fin.rev_succ]
      exact he i

end Variational
end RoundDrop
