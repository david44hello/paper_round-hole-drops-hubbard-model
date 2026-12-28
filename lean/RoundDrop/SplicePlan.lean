-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceCut
public import RoundDrop.SpliceGeometry
public import RoundDrop.BlowupPrice
public import RoundDrop.RigidityAnalysis

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open HubbardSurface.Sec1
open scoped Classical
variable {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d} {w : ℝ}

lemma cut_lip (θ : Cutoff) (Q : Window d) (hw : 1 ≤ w) :
    ∃ K, LipschitzWith K (Q.cut θ w) := by
  obtain ⟨K,hK⟩ := Blowup.cutoff_lip θ
  exact ⟨_,Blowup.cut_lip Q hK (zero_lt_one.trans_le hw)⟩

lemma cut_range (θ : Cutoff) (Q : Window d) (w : ℝ) (x : Space d) :
    Q.cut θ w x ∈ Set.Icc (0:ℝ) 1 := θ.range _

lemma cut_zero (θ : Cutoff) (hw : 1 ≤ w) {x : Space d} (hx : Q.depth x ≤ w) :
    Q.cut θ w x = 0 := θ.before _ ((div_le_one (by linarith : 0 < w)).mpr hx)

lemma cut_one (θ : Cutoff) (hw : 1 ≤ w) {x : Space d} (hx : 2*w ≤ Q.depth x) :
    Q.cut θ w x = 1 := θ.after _ ((le_div_iff₀ (by linarith : 0 < w)).mpr hx)

/-- Pointwise data of the surgery. M acts on the occupied spinors.
b is the compact spinor envelope of the added sea, ψ the exterior
scalar amplitude. The common line is n. -/
structure Plan (θ : Cutoff) (Q : Window d) (e : Exterior) (u : Orbitals d) (w : ℝ) where
  M : Space d → Line
  b : Space d → Spinor
  ψ : Space d → ℝ
  p : Direction
  n : Space d → Direction
  lipM : ∃ L, LipschitzWith L M
  lipB : ∃ L, LipschitzWith L b
  lip : ∃ L, LipschitzWith L ψ
  compact : HasCompactSupport b
  contraction : ∀ x, ‖M x‖ ≤ 1
  range : ∀ x, ψ x ∈ Set.Icc (0:ℝ) 1
  budget : ∀ x, Q.cut θ w x ^ 2 + ‖b x‖^2 + ψ x ^ 2 ≤ 1
  unit : ‖p‖ = 1
  measurable : AEStronglyMeasurable n volume
  normalized : ∀ᵐ x ∂volume, ‖n x‖ = 1
  oldLine : ∀ᵐ x ∂volume, Q.cut θ w x ≠ 0 → ∀ v,
    line (n x) (M x (u.P x v)) = M x (u.P x v)
  seaLine : ∀ᵐ x ∂volume, line (n x) (b x) = b x
  same : ∀ᵐ x ∂volume, ψ x ≠ 0 → n x = p
  keep : ∀ x, 3*w < Q.depth x → M x = ContinuousLinearMap.id ℂ Spinor
  outer : ∀ x, Q.depth x ≤ -w → b x = 0
  inner : ∀ x, -w/2 ≤ Q.depth x → ψ x = 0
  tail : ∀ x, Q.depth x ≤ -w → ψ x = Q.tail e x

lemma gamma_le (hu : u.IsState) {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    u.gammaForm v ≤ ∫ x, ‖v x‖^2 := by
  have he : u.gammaForm v = u.gammaForm (hv.toLp v) := by
    unfold Orbitals.gammaForm
    refine tsum_congr fun i => ?_
    have h : (∫ x, ⟪u.G i x, v x⟫_ℂ) = ∫ x, ⟪u.G i x, hv.toLp v x⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [hv.coeFn_toLp] with x hx
      rw [hx]
    rw [h]
  rw [he,← Rigidity.analyze_sq hu,← wave_norm hv.coeFn_toLp]
  exact pow_le_pow_left₀ (norm_nonneg _) (Rigidity.analyze_bound hu _) 2

namespace Plan
variable (P : Plan θ Q e u w)

lemma envelope_le (x) : ‖P.b x‖ ≤ 1 := by
  nlinarith only [P.budget x,sq_nonneg (Q.cut θ w x),sq_nonneg (P.ψ x)]

lemma envelope_zero (hw : 1 ≤ w) {x : Space d} (hx : 2*w ≤ Q.depth x) : P.b x = 0 := by
  have hh := P.budget x
  rw [cut_one θ hw hx] at hh
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg (P.ψ x)])

def patch (hu : u.IsState) := edited hu (Q.cut θ w) P.M
def pull (v : Space d → Spinor) (x : Space d) :=
  Q.cut θ w x • (P.M x).adjoint (v x)

lemma pull_le (v : Space d → Spinor) (x : Space d) :
    ‖P.pull v x‖^2 ≤ (Q.cut θ w x)^2 * ‖v x‖^2 := by
  rw [pull,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine pow_le_pow_left₀ (norm_nonneg _) (((P.M x).adjoint.le_opNorm (v x)).trans ?_) 2
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using P.contraction x)

lemma pull_mem (hw : 1 ≤ w) {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    MemLp (P.pull v) 2 volume := by
  have ha : Continuous (fun p : Line × Spinor => p.1.adjoint p.2) :=
    (ContinuousLinearMap.adjoint.continuous.comp continuous_fst).clm_apply continuous_snd
  refine hv.mono ((cut_lip θ Q hw).choose_spec.continuous.aestronglyMeasurable.smul
    (ha.comp_aestronglyMeasurable
      (P.lipM.choose_spec.continuous.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))) ?_
  filter_upwards with x
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (P.pull_le v x).trans (mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (cut_range θ Q w x).1 (cut_range θ Q w x).2))

lemma patch_sobolev (hw : 1 ≤ w) (hu : u.IsState) : (P.patch hu).Sobolev :=
  ((source_sobolev hu u.spin).cut (cut_lip θ Q hw).choose_spec
    (cut_range θ Q w)).modify P.lipM.choose_spec P.contraction

lemma patch_form (hw : 1 ≤ w) (hu : u.IsState) {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    ‖response (P.patch hu).A v‖^2 = u.gammaForm (P.pull v) :=
  edited_form hu (cut_lip θ Q hw).choose_spec (cut_range θ Q w)
    P.lipM.choose_spec P.contraction hv

lemma patch_fixes (hu : u.IsState) :
    ∀ᵐ x ∂volume, ∀ c, line (P.n x) ((P.patch hu).A x c) = (P.patch hu).A x c := by
  have h := source_range hu u.spin (localLine u)
    (Eventually.of_forall fun x => localLine_apply _ x)
  filter_upwards [h,P.oldLine] with x hx ho c
  let v := (source hu u.spin).A x c
  change line (P.n x) (P.M x (Q.cut θ w x • v)) = P.M x (Q.cut θ w x • v)
  by_cases hz : Q.cut θ w x = 0
  · simp [hz]
  have he : u.P x v = v := (localLine_apply u x v).symm.trans (hx c)
  have hm := ho hz v
  rw [he] at hm
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) _ v,map_smul,map_smul,hm]

end Plan
end RoundDrop.Splice
