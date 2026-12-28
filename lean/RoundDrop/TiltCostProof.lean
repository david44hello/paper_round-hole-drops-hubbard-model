-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostBessel
public import RoundDrop.TiltCostTexture
public import RoundDrop.TiltCostValues

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open HubbardRegion.Discrete

variable {j : ℕ} {R : ℝ}

namespace Texture
variable (T : Texture d j)

def vector (R t : ℝ) (i : Fin j) (z : Site d) : Spinor :=
  (Real.sqrt (R^d.toNat))⁻¹ • t • T.b i z

lemma vector_off (R t : ℝ) (i : Fin j) : Off T.Ω (T.vector R t i) :=
  fun z hz => by simp [vector,T.off i z hz]

lemma lifted (hr : 0 < R) (t : ℝ) (i : Fin j) :
    scaled d R (locate d R) (T.vector R t i) = t • T.values R i := by
  funext x
  change Real.sqrt (R^d.toNat) • ((Real.sqrt (R^d.toNat))⁻¹ • t • T.b i (locate d R x)) = _
  rw [smul_inv_smul₀ (by positivity : Real.sqrt (R^d.toNat) ≠ 0)]
  rfl

lemma lifted_L2 (hr : 0 < R) (t : ℝ) (i : Fin j) :
    (lift_mem hr (T.vector_off R t i)).toLp _ = t • (T.values_mem hr i).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  apply Lp.ext
  refine (lift_mem hr (T.vector_off R t i)).coeFn_toLp.trans ?_
  rw [T.lifted hr]
  exact ((T.values_mem hr i).const_smul t).coeFn_toLp.symm

lemma vector_fixed (R t : ℝ) (i : Fin j) (z : Site d) (hz : z ∈ T.Ω) :
    (rankOneProj (SpinFrame.baseSpinor (T.m z)).ofLp).mulVec (T.vector R t i z).ofLp =
      (T.vector R t i z).ofLp := by
  have hh : act (outer (SpinFrame.baseSpinor (T.m z))) (T.vector R t i z) = T.vector R t i z := by
    rw [act_outer,← SpinFrame.baseSpinor_pauliProject (T.unit z hz),
      vector,Smooth.proj_real,Smooth.proj_real,T.aligned i z hz]
  exact congrArg WithLp.ofLp hh

lemma family (hr : 0 < R) (t : ℝ)
    (hb : ∀ v : Wave d, ∑ i, ‖⟪v,t • (T.values_mem hr i).toLp _⟫_ℂ‖^2 ≤ ‖v‖^2) :
    ∃ F : Family d j, F.sample.m = T.m ∧ ∀ i, F.wave R i = t • T.values R i := by
  have hb' (v : Wave d) :
      ∑ i, ‖⟪v,(lift_mem hr (T.vector_off R t i)).toLp _⟫_ℂ‖^2 ≤ ‖v‖^2 := by
    simp_rw [T.lifted_L2 hr t]
    exact hb v
  have hχ (z) (hz : z ∈ T.Ω) :
      ∑ a, ‖(SpinFrame.baseSpinor (T.m z)).ofLp a‖^2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq,SpinFrame.baseSpinor_norm (T.unit z hz),one_pow]
  let F : Family d j := {
    Ω := T.Ω
    χ := fun z => (SpinFrame.baseSpinor (T.m z)).ofLp
    ψ := fun i z => (T.vector R t i z).ofLp
    unit := hχ
    off := fun i z hz => by rw [T.vector_off R t i z hz]; rfl
    align := T.vector_fixed R t
    bessel := lift_bessel hr (T.vector_off R t) hb' }
  refine ⟨F,?_,fun i => T.lifted hr t i⟩
  funext z
  by_cases hz : z ∈ T.Ω
  · exact (F.sample.m_eq hz).trans (SpinFrame.baseSpinor_bloch (T.unit z hz))
  exact (F.sample.m_off z hz).trans (T.empty z hz).symm

end Texture

variable {u : Orbitals d} {S : Finset ℕ}

lemma active_ortho (hu : u.IsState) (hS : ∀ i ∈ S, 0 < u.ν i) :
    Orthonormal ℂ (fun i : Fin S.card =>
      (show MemLp (u.G (index S i)) 2 volume from (hu.h1 _).1).toLp _) := by
  rw [orthonormal_iff_ite]
  intro i k
  rw [Direct.gram_pair]
  simpa [index,Subtype.val_inj] using hu.gram _ _
    (hS _ (S.equivFin.symm i).property) (hS _ (S.equivFin.symm k).property)

/-- Finite interpolation including normalization, with accuracy chosen
independently of the lattice turning and translation estimates. -/
theorem grid_density (d : Dim) : GridDensity d := by
  intro u hu S hS ε hε
  let η := ε / (1+Real.sqrt S.card)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ ε := div_le_self hε.le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  obtain ⟨B,hB⟩ := textures hu hS hη
  refine ⟨B,fun R hR hr => ?_⟩
  obtain ⟨T,hm,hv⟩ := hB R hR hr
  let H : Fin S.card → Wave d := fun i => (T.values_mem hr i).toLp _
  obtain ⟨hb,hv'⟩ := correct_family (H := H) (active_ortho hu hS) hη
    (fun i => by rw [show H i = (T.values_mem hr i).toLp _ from rfl,lp_dist]; exact hv i)
  obtain ⟨F,he,hf⟩ := T.family hr _ hb
  refine ⟨F,?_,fun i => ?_⟩
  · have hfield : F.sample.field hr = (T.spin_mem hr).toLp _ := by
      have hl : MemLp (fun x => F.sample.m (locate d R x)) 2 volume :=
        (mesh_whole d hr).mem F.sample.m_off _
      apply Lp.ext
      refine hl.coeFn_toLp.trans ?_
      rw [he]
      exact (T.spin_mem hr).coeFn_toLp.symm
    rw [hfield,Lp.dist_edist,Lp.edist_toLp_toLp,toReal_eLpNorm]
    exact hm.trans hη'
  rw [hf]
  have hh := hv' i
  unfold H at hh
  rw [← MemLp.toLp_const_smul,lp_dist] at hh
  exact hh.trans_eq (mul_div_cancel₀ ε (by positivity : 1+Real.sqrt S.card ≠ 0))

end RoundDrop.TiltCost
