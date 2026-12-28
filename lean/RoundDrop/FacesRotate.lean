-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesCore

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces.Tile
open Set SpinFrame
variable {d : Dim} (t : Tile d)

/-- Derivatives of the pullback mix the spatial index only. -/
def rotate (z : Fin d.toNat → Spinor) (i : Fin d.toNat) : Spinor :=
  ∑ j, (t.U.symm (axis (d := d) i) j) • z j

private lemma scalar_square (z : Fin d.toNat → ℝ) :
    ∑ i, (∑ j, (t.U.symm (axis (d := d) i) j) * z j)^2 = ∑ j, (z j)^2 := by
  let w : Space d := WithLp.toLp 2 z
  let B := EuclideanSpace.basisFun (Fin d.toNat) ℝ
  have h (i) : (∑ j, (t.U.symm (axis (d := d) i) j) * z j) = ⟪B i, t.U w⟫_ℝ := by
    rw [← t.U.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [B, w, axis, dotProduct]
  simp_rw [h]
  rw [B.sum_sq_inner_right,t.U.norm_map,← B.sum_sq_inner_right]
  simp [B, w, EuclideanSpace.inner_single_left]

lemma rotate_square (z : Fin d.toNat → Spinor) :
    ∑ i, ‖t.rotate z i‖^2 = ∑ j, ‖z j‖^2 := by
  let B := stdOrthonormalBasis ℝ Spinor
  simp_rw [← B.sum_sq_inner_right]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ⟪B j, z i⟫_ℝ ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rotate,inner_sum,real_inner_smul_right]
  exact t.scalar_square (fun i => ⟪B j, z i⟫_ℝ)

private lemma proj_rotate (a : Orbitals d) (x : Space d) (z : Fin d.toNat → Spinor)
    (i : Fin d.toNat) :
    a.P x (t.rotate z i) = t.rotate (fun j => a.P x (z j)) i := by
  by_cases hx : x ∈ a.occupied
  · let P : Spinor →ₗ[ℝ] Spinor := {
      toFun := pauliProject (a.spin x)
      map_add' := pauliProject_add _
      map_smul' := pauliProject_real_smul _ }
    simp only [Orbitals.P,ite_eq_left hx,rotate]
    exact (map_sum P _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul P _ _)
  simp [Orbitals.P,hx,rotate]

lemma rotate_kinetic (a : Orbitals d) (x : Space d) (z : Fin d.toNat → Spinor) :
    (∑ i, (‖a.P x (t.rotate z i)‖^2 + alpha d * ‖t.rotate z i - a.P x (t.rotate z i)‖^2)) =
      ∑ j, (‖a.P x (z j)‖^2 + alpha d * ‖z j - a.P x (z j)‖^2) := by
  have h (i) : t.rotate z i - t.rotate (fun j => a.P x (z j)) i =
      t.rotate (fun j => z j - a.P x (z j)) i := by
    simp only [rotate,smul_sub,Finset.sum_sub_distrib]
  simp_rw [t.proj_rotate, h, Finset.sum_add_distrib, ← Finset.mul_sum, t.rotate_square]

private lemma ibp {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (hf : H1 (whole d) f g) {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (w : Space d) :
    (∫ x, φ x • (∑ j, w j • g j x)) = -(∫ x, fderiv ℝ φ x w • f x) := by
  have h (j) : WeakPartial (axis (d := d) j) f (g j) := (hf.2 j).2
  have hw : ∑ j, w j • axis (d := d) j = w := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, axis] using
      (EuclideanSpace.basisFun (Fin d.toNat) ℝ).sum_repr w
  have he (x) : fderiv ℝ φ x w = ∑ j, w j * fderiv ℝ φ x (axis (d := d) j) := by
    conv_lhs => rw [← hw,map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [he, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [integral_finsetSum,integral_finsetSum,← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [smul_comm _ (w j), integral_smul, (h j).2.2 φ hφ hc, smul_neg]
  · intro j _
    have hd := (hφ.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := axis (d := d) j))
    exact ((h j).1.integrable_smul_left_of_hasCompactSupport hd
      (hc.fderiv_apply ℝ (axis (d := d) j))).smul (w j)
  · intro j _
    exact ((h j).2.1.smul (w j)).integrable_smul_left_of_hasCompactSupport hφ.continuous hc

private lemma place_deriv (φ : Space d → ℝ) (i : Fin d.toNat) (x : Space d) :
    fderiv ℝ (φ ∘ t.place) (t.coord x) (t.U.symm (axis (d := d) i)) =
      fderiv ℝ φ x (axis (d := d) i) := by
  let e := t.U.toContinuousLinearEquiv
  change fderiv ℝ ((fun y => φ (y+t.p)) ∘ e) (t.coord x) _ = _
  rw [e.comp_right_fderiv, fderiv_comp_add_right]
  change fderiv ℝ φ (t.place (t.coord x)) (t.U (t.U.symm (axis (d := d) i))) = _
  simp

set_option maxHeartbeats 500000 in
lemma rotate_h1 {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (hf : H1 (whole d) f g) :
    H1 (whole d) (f ∘ t.coord) (fun i x => t.rotate (fun j => g j (t.coord x)) i) := by
  have hm : MemLp (f ∘ t.coord) 2 volume := hf.1.comp_measurePreserving t.preserves
  refine ⟨hm, fun i => ?_⟩
  have hg : MemLp (fun x => t.rotate (fun j => g j (t.coord x)) i) 2 volume :=
    memLp_finsetSum _ (f := fun j x => t.U.symm (axis (d := d) i) j • g j (t.coord x))
      (fun j _ => (((hf.2 j).1).comp_measurePreserving t.preserves).const_smul
        (t.U.symm (axis (d := d) i) j))
  refine ⟨hg,hm.locallyIntegrable (by norm_num),hg.locallyIntegrable (by norm_num),?_⟩
  intro φ hφ hc
  have hp : ContDiff ℝ ∞ (φ ∘ t.place) := hφ.comp (by unfold place; fun_prop)
  have hcp : HasCompactSupport (φ ∘ t.place) := hc.comp_homeomorph t.chart.symm
  let w := t.U.symm (axis (d := d) i)
  have he := ibp hf hp hcp w
  rw [← t.preserves.integral_comp t.chart.measurableEmbedding
        (fun x => (φ ∘ t.place) x • ∑ j, w j • g j x),
      ← t.preserves.integral_comp t.chart.measurableEmbedding
        (fun x => fderiv ℝ (φ ∘ t.place) x w • f x)] at he
  simp only [Function.comp_apply, t.place_coord, w, t.place_deriv] at he
  exact he

end Faces.Tile
end RoundDrop
