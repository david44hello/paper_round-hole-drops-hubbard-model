-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.RealTest

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Variation HubbardRegion.Closure
open scoped Classical
variable {d : Dim} {j : ℕ} {F : Tuple d j} {e : Fin j → ℝ}
  {f : Space d → ℝ} {K : NNReal} {c C : ℝ}

lemma fixed_value (hf : Admissible (whole d) F) :
    ∀ᵐ x ∂volume, ∀ i, project F x (F.value i x) = F.value i x := by
  have hr : ∀ᵐ x ∂volume, ∃ w, Ortho.LineAt F x w := hf.2.2
  filter_upwards [hr] with x hx i
  by_cases hp : x ∈ phase F
  · exact fixes hp hx i
  simp [zero_off_phase F hp,project]

def tested (F : Tuple d j) (f : Space d → ℝ) := weighted F f (fun a => dAxis a f)

lemma mixed_expansion {x : Space d} (hx : ∀ i, project F x (F.value i x) = F.value i x) :
    mixedK F (tested F f) x = f x * kineticDensity F x +
      ∑ a, dAxis a f x * ∑ i, (⟪F.value i x,F.grad i a x⟫_ℂ).re := by
  unfold mixedK
  simp only [tested,weighted,paired_linear _ _ (hx _),Finset.sum_add_distrib,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,Closure.inner_re,RCLike.re_to_complex]

lemma value_pair (F : Tuple d j) (f : Space d → ℝ) (i : Fin j) (x : Space d) :
    ⟪F.value i x,(tested F f).value i x⟫_ℝ = f x * ‖F.value i x‖^2 := by
  simp only [tested,weighted,real_inner_smul_right,real_inner_self_eq_norm_sq]

lemma lip_identity (hj : 1 ≤ j) (hf : Minimizes (whole d) F)
    (he : EigenTuple (whole d) F e) (h : LipschitzWith K f) :
    tupleEnergy F f = ∫ x, f x * levelDensity F e x := by
  let G := tested F f
  have hv := fixed_value hf.1.1
  have hg : SobolevTuple (whole d) G := lip_weight hj hf h
  have hp (i) : ∀ᵐ x ∂volume, project F x (G.value i x) = G.value i x := by
    filter_upwards [hv] with x hx
    simpa only [G,tested,weighted,zero_smul,add_zero,hx] using
      projected_mul_add F x (F.value i x) 0 (f x) 0
  have hm := mixed_eigen hf.1.1.1 he hg hp
  have hi (i) : Integrable (fun x => ⟪F.value i x,G.value i x⟫_ℝ) volume :=
    intReal (tupleL2 hf.1 i) (hg i).1
  have hw := integrable_finsetSum Finset.univ (fun i _ => (hi i).const_mul (e i))
  have ha : Integrable ((phase F).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff₀ (tuple_phase hf.1)).mpr (integrableOn_const hf.1.2.1)
  let A := fun x => aCost d * (phase F).indicator f x -
    kappaConst d * ∑ i, ⟪F.value i x,G.value i x⟫_ℝ
  have hif : Integrable ((phase F).indicator f) volume := by
    have hb := supported_weight h.continuous hj hf
    refine (memLp_one_iff_integrable.mp (hb.mul (r := 1) (memLp_one_iff_integrable.mpr ha))).congr ?_
    filter_upwards with x
    by_cases hx : x ∈ phase F <;> simp [hx]
  have hA : Integrable A volume :=
    (hif.const_mul _).sub ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
  unfold tupleEnergy
  trans ∫ x, mixedK F G x + A x
  · apply integral_congr_ae
    filter_upwards [hv] with x hx
    simp only [A,G,mixed_expansion hx,value_pair,← Finset.mul_sum,density]
    by_cases hh : x ∈ phase F <;> simp only [Set.indicator_of_mem,Set.indicator_of_notMem,hh,
      not_false_eq_true] <;> ring
  have hk : Integrable (mixedK F G) volume := mixedK_integrable hf.1.1.1 hg
  rw [integral_add hk hA,hm,← integral_add hw hA]
  apply integral_congr_ae
  filter_upwards with x
  simp only [A,G,levelDensity,value_pair,sub_mul, Finset.sum_sub_distrib,
    mul_left_comm (e _) (f x), ← Finset.mul_sum]
  by_cases hh : x ∈ phase F <;> simp [hh] <;> ring

/-- All three estimates, with one constant independent of the number of holes. -/
theorem density_of_bounds (hb : Size.Bounds d c C) : DensityIdentity d := by
  obtain ⟨M,hM,hv⟩ := local_density_bound hb
  obtain ⟨N,hN,hg⟩ := local_gradient_bound hb
  refine ⟨M+N,add_pos hM hN,fun j hj F hf => ?_⟩
  obtain ⟨hd,he⟩ := hv j hj F hf
  refine ⟨hd.mono (fun _ hx => hx.trans (le_add_of_nonneg_right hN.le)),
    fun y => (hg j hj F hf y).trans (le_add_of_nonneg_left hM.le),fun e h hm => ⟨?_,?_⟩⟩
  · rintro f ⟨K,hf'⟩
    exact lip_identity hj hf h hf'
  filter_upwards [he e h hm] with x hx
  refine hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN.le) ?_)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

end RoundDrop
