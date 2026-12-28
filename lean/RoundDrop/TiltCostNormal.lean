-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostSlopes
public import RoundDrop.TiltCostPassage
public import HubbardRegion.Closed.Charts
public import HubbardRegion.Closed.Scalar

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open HubbardRegion.Discrete
variable {j : ℕ} {u : Orbitals d}

/-- A varying integrable upper bound suffices if its integral converges.
Clip both the summand and the remainder against their limits. -/
lemma integral_squeeze {f g : ℕ → Space d → ℝ} {p q : Space d → ℝ}
    (hf : ∀ n, Integrable (f n) volume) (hg : ∀ n, Integrable (g n) volume)
    (hp : Integrable p volume) (hq : Integrable q volume)
    (hle : ∀ n x, 0 ≤ f n x ∧ f n x ≤ g n x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (p x)))
    (hu : ∀ᵐ x ∂volume, Tendsto (fun n => g n x) atTop (𝓝 (q x)))
    (hi : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ x, q x))) :
    Tendsto (fun n => ∫ x, f n x) atTop (𝓝 (∫ x, p x)) := by
  have clip (F : ℕ → Space d → ℝ) (v : Space d → ℝ)
      (hF : ∀ n, Integrable (F n) volume) (hv : Integrable v volume)
      (hpos : ∀ n x, 0 ≤ F n x)
      (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (v x))) :
      Tendsto (fun n => ∫ x, min (F n x) (v x)) atTop (𝓝 (∫ x, v x)) := by
    refine tendsto_integral_of_dominated_convergence v
      (fun n => ((hF n).inf hv).aestronglyMeasurable) hv ?_ ?_
    · intro n
      filter_upwards [hl] with x hx
      have hvx := ge_of_tendsto hx (Eventually.of_forall fun m => hpos m x)
      rw [Real.norm_of_nonneg (le_min (hpos n x) hvx)]
      exact min_le_right _ _
    filter_upwards [hl] with x hx
    simpa using hx.min (tendsto_const_nhds (x := v x))
  have h₁ := clip f p hf hp (fun n x => (hle n x).1) ht
  have h₂ := clip (fun n x => g n x - f n x) (fun x => q x - p x) (fun n => (hg n).sub (hf n))
    (hq.sub hp) (fun n x => sub_nonneg.mpr (hle n x).2)
    (by filter_upwards [hu,ht] with x hx hy; exact hx.sub hy)
  have h₃ := hi.sub h₂
  rw [integral_sub hq hp,sub_sub_cancel] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₃ (fun n =>
    integral_mono ((hf n).inf hp) (hf n) (fun x => min_le_left _ _)) (fun n => ?_)
  rw [le_sub_comm,← integral_sub (hg n) (hf n)]
  exact integral_mono (((hg n).sub (hf n)).inf (hq.sub hp)) ((hg n).sub (hf n))
    (fun x => min_le_left _ _)

/-- The gradient of an occupied orbital vanishes off the original region.
This also handles the different exterior weight of the planar lattice form. -/
lemma grad_off (hu : u.IsState) {i : ℕ} (hi : 0 < u.ν i) (a : Fin d.toNat) :
    ∀ᵐ x ∂volume, x ∉ u.occupied → u.grad i a x = 0 := by
  let G : Tuple d 1 := ⟨fun _ => u.G i,fun _ => u.grad i⟩
  have hg : SobolevTuple (whole d) G := fun _ => hu.h1 i
  have hc := Closure.chart_whole (d := d)
  have hzero := Closure.chart_zero hc (hg 0).1 ((hg 0).2 a).1
    (Closure.interior_zero hc.1 (Closure.lift_interior hc hg) 0 a)
  filter_upwards [hu.aligned i hi,hzero] with x hx hz
  intro ho
  exact hz (hx.symm.trans (by simp [Orbitals.P,ho]))

namespace Family

variable (F : Family d j)

lemma q_inside {x : Site d} (hx : x ∈ F.Ω) (v : Spinor) :
    F.q x v = ‖v - pauliProject (F.sample.m x) v‖^2 := by
  have hm : x ∈ F.sample.Ω := hx
  rw [q,weight,ite_eq_left (Or.inl hx),one_mul,F.sample.m_eq hm,
    Pieces.bloch_project _ (F.sample.spinor_norm hm),proj,ite_eq_left hx]
  rw [show rankOneProj (F.χ x) = outer (F.sample.spinor x) by rfl,act_outer]

lemma q_bounds (x : Site d) (v : Spinor) : 0 ≤ F.q x v ∧ F.q x v ≤ ‖v‖^2 := by
  by_cases hx : x ∈ F.Ω
  · rw [F.q_inside hx]
    exact ⟨sq_nonneg _, (le_add_of_nonneg_left (sq_nonneg _)).trans_eq
      (Pieces.pauli_contract _ (F.sample.m_unit hx) v)⟩
  have he : act (F.proj x) v = 0 := by simp [act,proj,hx]
  rw [q, he, sub_zero]
  have hw : F.weight x ∈ Set.Icc (0:ℝ) 1 := by unfold weight; split <;> norm_num
  exact ⟨mul_nonneg hw.1 (sq_nonneg _),mul_le_of_le_one_left (sq_nonneg _) hw.2⟩

lemma q_integrable {R : ℝ} (hr : 0 < R) (i : Fin j) (s : ℕ) (y : Site d) :
    Integrable (fun x => F.q (locate d R x) (F.slope R i s y x)) volume := by
  let H (z : Site d) := F.q z ((R / (s:ℝ)) •
    (Real.sqrt (R^d.toNat) • F.v i (z+y) - Real.sqrt (R^d.toNat) • F.v i z))
  have he : (fun x => F.q (locate d R x) (F.slope R i s y x)) = H ∘ locate d R := by
    funext x
    simp only [slope,wave,scaled,locate_add hr,H,Function.comp_apply]
  have hl : Measurable (locate d R) := by unfold locate; fun_prop
  apply ((F.slope_mem hr i s y).integrable_norm_pow (p := 2) (by decide)).mono'
  · rw [he]
    exact ((measurable_of_countable H).comp hl).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (F.q_bounds _ _).1]
  exact (F.q_bounds _ _).2

end Family

lemma q_pointwise {F : ℕ → Family d j} {y : ℕ → Site d} {v : ℕ → Spinor}
    {w : Spinor} {x : Space d}
    (hm : Tendsto (fun n => (F n).sample.m (y n)) atTop (𝓝 (u.magnet x)))
    (hv : Tendsto v atTop (𝓝 w))
    (hx : x ∈ u.occupied → ‖u.spin x‖ = 1) (hz : x ∉ u.occupied → w = 0) :
    Tendsto (fun n => (F n).q (y n) (v n)) atTop (𝓝 (‖w - u.P x w‖^2)) := by
  by_cases ho : x ∈ u.occupied
  · rw [Orbitals.magnet,Set.indicator_of_mem ho] at hm
    have h1 := hm.norm
    rw [hx ho] at h1
    have hp := Smooth.proj_smooth.continuous.continuousAt.tendsto.comp (hm.prodMk_nhds hv)
    rw [Orbitals.P,ite_eq_left ho]
    refine ((hv.sub hp).norm.pow 2).congr' ?_
    filter_upwards [h1.eventually_const_lt zero_lt_one] with n hn
    have hmem : y n ∈ (F n).Ω := by
      by_contra he
      rw [(F n).sample.m_off _ he,norm_zero] at hn
      exact lt_irrefl _ hn
    exact ((F n).q_inside hmem _).symm
  rw [hz ho,Orbitals.P,ite_eq_right ho,sub_self,norm_zero,zero_pow (by decide)]
  exact squeeze_zero (fun n => ((F n).q_bounds _ _).1) (fun n => ((F n).q_bounds _ _).2)
    (by simpa only [hz ho,norm_zero,zero_pow (by decide : 2 ≠ 0)] using hv.norm.pow 2)

/-- Simultaneous strong convergence of the spin field and a difference
quotient gives the normal cost. No uniform bound on the quotient is needed. -/
lemma dirCost_limit {F : ℕ → Family d j} {g : Mesh} (hu : u.IsState)
    (hm : Tendsto (fun n => (F n).sample.field (g.pos n)) atTop (𝓝 (hu.magnet_bound.toLp _)))
    {w : Space d → Spinor} (hw : MemLp w 2 volume)
    (hz : ∀ᵐ x ∂volume, x ∉ u.occupied → w x = 0) (i : Fin j) (s : ℕ → ℕ) (y : ℕ → Site d)
    (hs : StrongL2 volume (fun n => (F n).slope (g.R n) i (s n) (y n)) w) :
    Tendsto (fun n => (F n).dirCost (g.R n) i (s n) (y n)) atTop
      (𝓝 (∫ x, ‖w x - u.P x (w x)‖^2)) := by
  let V n := (F n).slope (g.R n) i (s n) (y n)
  let Y n := locate d (g.R n)
  have hv (n) : MemLp (V n) 2 volume := (F n).slope_mem (g.pos n) _ _ _
  have hs' := tendstoInMeasure_of_tendsto_eLpNorm (μ := volume) (p := 2)
    (f := V) (g := w) (by norm_num) hs
  have hb (n) : MemLp (fun x => (F n).sample.m (Y n x)) 2 volume :=
    (mesh_whole d (g.pos n)).mem (F n).sample.m_off _
  have hm' := tendstoInMeasure_of_tendsto_eLpNorm (μ := volume) (p := 2)
    (f := fun n x => (F n).sample.m (Y n x)) (g := u.magnet) (by norm_num)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hb _ hu.magnet_bound).mp hm)
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨a,ha,hma⟩ := (hm'.comp hr).exists_seq_tendsto_ae
  obtain ⟨b,hb',hvb⟩ := (hs'.comp (hr.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  let k := r ∘ a ∘ b
  have hk : Tendsto k atTop atTop := hr.comp (ha.tendsto_atTop.comp hb'.tendsto_atTop)
  refine ⟨a ∘ b, integral_squeeze
    (f := fun n x => (F (k n)).q (Y (k n) x) (V (k n) x))
    (g := fun n x => ‖V (k n) x‖^2) (q := fun x => ‖w x‖^2)
    (fun n => (F (k n)).q_integrable (g.pos _) i (s (k n)) (y (k n)))
    (fun n => (hv _).integrable_norm_pow (p := 2) (by decide))
    ((hw.sub (hu.projected hw)).integrable_norm_pow (p := 2) (by decide))
    (hw.integrable_norm_pow (p := 2) (by decide))
    (fun n x => (F _).q_bounds _ _) ?_ ?_ ((Touch.strong_sq hs hv hw).comp hk)⟩
  · filter_upwards [hma,hvb,hz,hu.unit] with x hm₁ hv₁ hz₁ hx
    exact q_pointwise (F := F ∘ k) (y := fun n => Y (k n) x) (u := u)
      ((hm₁).comp hb'.tendsto_atTop) hv₁ hx hz₁
  filter_upwards [hvb] with x hx
  exact hx.norm.pow 2

end RoundDrop.TiltCost
