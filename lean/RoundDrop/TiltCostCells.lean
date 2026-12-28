-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostSpin

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open HubbardRegion.Discrete

lemma mesh_error {R : ℝ} (hr : 0 < R) (x : Space d) :
    dist x (offset R (locate d R x)) ≤ Real.sqrt d.toNat / R := by
  rw [dist_eq_norm,le_div_iff₀ hr,Real.le_sqrt (by positivity) (by positivity),
    mul_pow,EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]
  calc
    _ ≤ ∑ _ : Fin d.toNat, (1:ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_pow,PiLp.sub_apply]
      change ( (x a - (⌊R*x a⌋ : ℝ)/R) * R )^2 ≤ 1
      rw [sub_mul,div_mul_cancel₀ _ hr.ne',mul_comm]
      exact pow_le_one₀ (sub_nonneg.mpr (Int.floor_le _))
        (by linarith only [Int.lt_floor_add_one (R*x a)])
    _ = _ := by simp

section
variable {E : Type} [NormedAddCommGroup E]
  {f : Space d → E}

/-- Only finitely many lattice anchors can meet a compact support. -/
lemma anchor_finite (hc : HasCompactSupport f) {R : ℝ} (hr : 0 < R) :
    ∃ T : Finset (Site d), Off T (f ∘ offset R) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨N,hN⟩ := exists_nat_gt (C*R)
  refine ⟨Fintype.piFinset (fun _ => Finset.Icc (-(N:ℤ)) (N:ℤ)),?_⟩
  intro z hz
  by_contra he
  apply hz
  refine Fintype.mem_piFinset.mpr fun a => Finset.mem_Icc.mpr ?_
  have h : ‖offset R z‖ ≤ C := hC _ (subset_tsupport f he)
  have ha : |(z a : ℝ) / R| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (offset R z) a).trans h
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr] at ha
  have ha' := abs_le.mp (ha.trans hN.le)
  exact_mod_cast ha'

lemma lp_mono {G : Type} [NormedAddCommGroup G] {g : Space d → G}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (he : ∀ᵐ x ∂volume, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f 2 volume ≤ lpNorm g 2 volume := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf.aestronglyMeasurable he)

lemma anchor_approx (hc : HasCompactSupport f) (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ R ≥ B, 0 < R →
      lpNorm (f - (f ∘ offset R ∘ locate d R)) 2 volume ≤ ε := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  let U := Metric.closedBall (0:Space d) (C+1)
  let b := U.indicator (fun _ => (1:ℝ))
  have hb : MemLp b 2 volume :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
      (.inr measure_closedBall_lt_top.ne)
  let t := ε / (lpNorm b 2 volume + 1)
  have hn : 0 ≤ lpNorm b 2 volume := lpNorm_nonneg
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) t ht
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((tendsto_const_nhds (x := Real.sqrt d.toNat) |>.div_atTop
      (tendsto_id (α := ℝ))).eventually_lt_const (lt_min hδ one_pos))
  refine ⟨B,fun R hR hr => ?_⟩
  have he : lpNorm (f - (f ∘ offset R ∘ locate d R)) 2 volume ≤
      lpNorm (t • b) 2 volume := by
    obtain ⟨T,hT⟩ := anchor_finite hc hr
    have hi : MemLp (f ∘ offset R ∘ locate d R) 2 volume := (mesh_whole d hr).mem hT _
    refine lp_mono ((hf.memLp_of_hasCompactSupport hc).sub hi) (hb.const_smul t) ?_
    filter_upwards with x
    let y := offset R (locate d R x)
    have hy : dist x y < min δ 1 := (mesh_error hr x).trans_lt (hB R hR)
    change ‖f x - f y‖ ≤ ‖t • b x‖
    by_cases hx : x ∈ U
    · rw [norm_smul,Real.norm_of_nonneg ht.le,show b x = 1 from Set.indicator_of_mem hx _,
        norm_one,mul_one,← dist_eq_norm]
      exact (h (lt_min_iff.mp hy).1).le
    have hx' : C+1 < ‖x‖ := by simpa [U,Metric.mem_closedBall] using hx
    have hzero (z : Space d) (hz : C < ‖z‖) : f z = 0 := by
      by_contra hn
      exact hz.not_ge (hC _ (subset_tsupport f hn))
    have hh : C < ‖y‖ := by
      linarith only [hx',(lt_min_iff.mp hy).2,norm_sub_norm_le x y,dist_eq_norm x y]
    rw [hzero x (by linarith),hzero y hh,sub_self,norm_zero]
    exact norm_nonneg _
  refine he.trans ?_
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg ht.le]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le)
    (div_mul_cancel₀ ε (by positivity : lpNorm b 2 volume + 1 ≠ 0)).le

variable [NormedSpace ℝ E]

/-- Simultaneous approximation of a constrained field by mesh values in
the same closed set. No measurability of the nearest-point selection is
needed, as it is evaluated only on the countable grid. -/
theorem cells [ProperSpace E] {K : Set E} (hk : IsClosed K) (hz : 0 ∈ K)
    (hf : MemLp f 2 volume) (ha : ∀ᵐ x ∂volume, f x ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ R ≥ B, 0 < R →
      ∃ (T : Finset (Site d)) (v : Site d → E), Off T v ∧ (∀ z, v z ∈ K) ∧
        lpNorm (v ∘ locate d R - f) 2 volume ≤ ε := by
  have hp : 0 < ε/4 := by positivity
  obtain ⟨g,hc,hg,ht,hm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨B,hB⟩ := anchor_approx hc ht hp
  refine ⟨B,fun R hR hr => ?_⟩
  obtain ⟨T,hT⟩ := anchor_finite hc hr
  choose v hv he using fun z : Site d => hk.exists_infDist_eq_dist ⟨0,hz⟩ (g (offset R z))
  have hle (z : Site d) (y : E) (hy : y ∈ K) :
      dist (g (offset R z)) (v z) ≤ dist (g (offset R z)) y := by
    rw [← he]
    exact Metric.infDist_le_dist_of_mem hy
  have ho : Off T v := by
    intro z h
    have hh := hle z 0 hz
    have h₀ : g (offset R z) = 0 := hT z h
    simpa [h₀] using hh
  refine ⟨T,v,ho,hv,?_⟩
  let w := g ∘ offset R ∘ locate d R
  have hw : MemLp w 2 volume := (mesh_whole d hr).mem hT _
  have hu : MemLp (v ∘ locate d R) 2 volume := (mesh_whole d hr).mem ho _
  have hg' : lpNorm (f-g) 2 volume ≤ ε/4 := by
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg).trans_eq (ENNReal.toReal_ofReal hp.le)
  have hx : lpNorm (w-f) 2 volume ≤ ε/4 + ε/4 := by
    rw [lpNorm_sub_comm]
    exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hf hm (by norm_num)).trans
      (add_le_add hg' (hB R hR hr))
  have hh : lpNorm (v ∘ locate d R - w) 2 volume ≤ lpNorm (w-f) 2 volume := by
    apply lp_mono (hu.sub hw) (hw.sub hf)
    filter_upwards [ha] with x hx
    simp only [Pi.sub_apply,← dist_eq_norm]
    rw [dist_comm]
    exact hle _ _ hx
  exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hu hw (by norm_num)).trans
    (by linarith only [hh,hx])

end
end RoundDrop.TiltCost
