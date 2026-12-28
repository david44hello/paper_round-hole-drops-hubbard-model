-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostDerivative
public import RoundDrop.TiltCostLimit

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open HubbardRegion.Discrete
variable {u : Orbitals d} {g : TiltCost.Mesh}

lemma strong_iff_lp {f : ℕ → Space d → Spinor} {v : Space d → Spinor}
    (hf : ∀ n, MemLp (f n) 2 volume) (hv : MemLp v 2 volume) :
    StrongL2 volume f v ↔ Tendsto (fun n => lpNorm (f n - v) 2 volume) atTop (𝓝 0) := by
  unfold StrongL2
  rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf _ hv,tendsto_iff_dist_tendsto_zero]
  simp only [lp_dist]

lemma delta_stable {f v : Space d → Spinor} (hf : MemLp f 2 volume)
    (hv : MemLp v 2 volume) (a : Fin d.toNat) {t ε : ℝ} (ht : t ≠ 0)
    (he : lpNorm (f-v) 2 volume ≤ |t| * ε) :
    lpNorm (delta (whole d) f t a - delta (whole d) v t a) 2 volume ≤ 2*ε := by
  have h : delta (whole d) f t a - delta (whole d) v t a =
      t⁻¹ • (shift (f-v) (t • axis a) - (f-v)) := by
    funext x
    simp only [delta,whole,id_eq,Pi.sub_apply,Pi.smul_apply,Discrete.shift,← smul_sub]
    rw [sub_sub_sub_comm]
  rw [h,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr ht)]
  refine (lpNorm_sub_le (shift_mem (hf.sub hv) _) (by norm_num)).trans ?_
  rw [shift_norm (hf.sub hv)]
  linarith only [he]

lemma delta_values (hu : u.IsState) {i : ℕ} (hi : 0 < u.ν i) (a : Fin d.toNat)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hn : ∀ n, t n ≠ 0)
    {f : ℕ → Space d → Spinor} (hf : ∀ n, MemLp (f n) 2 volume)
    (he : ∀ n, lpNorm (f n - u.G i) 2 volume ≤ |t n| * tol n) :
    StrongL2 volume (fun n => delta (whole d) (f n) (t n) a) (u.grad i a) := by
  have : (whole d).vol.IsAddRightInvariant := by
    change (volume : Measure (Space d)).IsAddRightInvariant
    infer_instance
  have hG : MemLp (u.G i) 2 volume := (hu.h1 i).1
  have hg : MemLp (u.grad i a) 2 volume := ((hu.h1 i).2 a).1
  have hf' (n) : MemLp (delta (whole d) (f n) (t n) a) 2 volume :=
    delta_mem (D := whole d) (hf n) _ _
  have hv (n) : MemLp (delta (whole d) (u.G i) (t n) a) 2 volume :=
    delta_mem (D := whole d) hG _ _
  have h₁ := (strong_iff_lp hv hg).mp (delta_limit hu hi a ht hn)
  have h₂ := (tol_limit.const_mul 2).add h₁
  rw [mul_zero,zero_add] at h₂
  refine (strong_iff_lp hf' hg).mpr (squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) h₂)
  exact (lp_triangle (hf' n) (hv n) hg).trans
    (add_le_add (delta_stable (hf n) hG a (hn n) (he n)) le_rfl)

lemma offset_step (R : ℝ) (a : Fin d.toNat) (s : ℕ) :
    offset R (Family.step (d := d) a s) = ((s:ℝ)/R) • axis a := by
  ext b
  by_cases h : b = a <;> simp [offset,Family.step,axis,EuclideanSpace.single,h]

lemma steps_of_values {j : ℕ} {F : ℕ → Family d j} (hu : u.IsState)
    {k : ℕ} (hk : 0 < u.ν k) (i : Fin j) (a : Fin d.toNat)
    (he : ∀ n, lpNorm ((F n).wave (g.R n) i - u.G k) 2 volume ≤
      (g.s n:ℝ)/g.R n * tol n)
    (s : ℕ → ℕ) (hs : ∀ n, Valid 1 (g.s n) (s n)) :
    StrongL2 volume (fun n => (F n).slope (g.R n) i (s n) (Family.step a (s n)))
      (u.grad k a) ∧
    StrongL2 volume (fun n => (F n).slope (g.R n) i (s n) (-(Family.step a (s n))))
      (-u.grad k a) := by
  let t (n) := (s n:ℝ)/g.R n
  have hp (n) : 0 < t n :=
    div_pos (Nat.cast_pos.mpr ((g.start n).trans (hs n).1)) (g.pos n)
  have ht : Tendsto t atTop (𝓝 0) := by
    have ht' := g.fine.const_mul 2
    rw [mul_zero] at ht'
    refine squeeze_zero (fun n => (hp n).le) (fun n => ?_) ht'
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (g.pos n).le
    exact_mod_cast (show s n ≤ 2*g.s n by simpa using (hs n).2.le)
  have he' (n) : lpNorm ((F n).wave (g.R n) i - u.G k) 2 volume ≤ t n * tol n :=
    (he n).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast (hs n).1) (g.pos n).le)
      (by unfold tol; positivity))
  have hf (n) := (F n).wave_mem (g.pos n) i
  constructor
  · have h := delta_values hu hk a ht (fun n => (hp n).ne') hf
      (fun n => by rw [abs_of_pos (hp n)]; exact he' n)
    have heq (n) : (F n).slope (g.R n) i (s n) (Family.step a (s n)) =
        delta (whole d) ((F n).wave (g.R n) i) (t n) a := by
      funext x
      simp only [Family.slope,offset_step,delta,whole,id_eq,t,inv_div]
    simp_rw [heq]
    exact h
  have hn : Tendsto (fun n => -t n) atTop (𝓝 0) := by simpa using ht.neg
  have h := delta_values hu hk a hn (fun n => neg_ne_zero.mpr (hp n).ne') hf
    (fun n => by rw [abs_neg,abs_of_pos (hp n)]; exact he' n)
  have ho (R : ℝ) (y : Site d) : offset R (-y) = - offset R y := by
    ext b
    simp [offset,neg_div]
  have heq (n) : (F n).slope (g.R n) i (s n) (-(Family.step a (s n))) =
      -delta (whole d) ((F n).wave (g.R n) i) (-t n) a := by
    funext x
    simp [Family.slope,ho,offset_step,delta,whole,t,inv_div]
  unfold StrongL2 at *
  simpa only [heq,neg_sub_neg,eLpNorm_sub_comm] using h

/-- Pure L² density, with no rate and no gradients. The mesh may be
made arbitrarily fine at fixed physical block length. -/
def GridDensity (d : Dim) : Prop :=
  ∀ (u : Orbitals d) (hu : u.IsState) (S : Finset ℕ), (∀ i ∈ S, 0 < u.ν i) →
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ R ≥ B, ∀ hr : 0 < R, ∃ F : Family d S.card,
      dist (F.sample.field hr) (hu.magnet_bound.toLp _) ≤ ε ∧
      ∀ i, lpNorm (F.wave R i - u.G (index S i)) 2 volume ≤ ε

theorem finite_of_grid (hd : GridDensity d) : FiniteBound d := by
  obtain ⟨c,hc,hmesh⟩ := mesh_estimate d
  refine ⟨c,hc,fun u hu z hz S hS => ?_⟩
  have ht (n) : 0 < tol n := by unfold tol; positivity
  let e := fun (n : ℕ) (ρ : ℝ) => if 0 < ρ then ρ * tol n else tol n
  have hpos (n) (ρ) : 0 < e n ρ := by
    unfold e
    split
    · exact mul_pos (by assumption) (ht n)
    exact ht n
  choose B hB using fun n ρ => hd u hu S hS (e n ρ) (hpos n ρ)
  obtain ⟨g,hg,hg'⟩ := hmesh B
  have hsel (n : ℕ) : ∃ F : Family d S.card,
      dist (F.sample.field (g.pos n)) (hu.magnet_bound.toLp _) ≤ (g.s n:ℝ)/g.R n * tol n ∧
      ∀ i, lpNorm (F.wave (g.R n) i - u.G (index S i)) 2 volume ≤
        (g.s n:ℝ)/g.R n * tol n := by
    have hp : 0 < (g.s n:ℝ)/g.R n := div_pos (Nat.cast_pos.mpr (g.start n)) (g.pos n)
    simpa only [e,ite_eq_left hp] using hB n _ _ (hg n) (g.pos n)
  choose F hm he' using hsel
  have hs : Samples g u hu S F := by
    refine ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg) hm ?_),
      fun i => ?_,fun i a => steps_of_values hu (hS _ (S.equivFin.symm i).property)
        i a (fun n => he' n i)⟩
    · simpa using (g.fine.mul tol_limit)
    refine (strong_iff_lp (fun n => (F n).wave_mem (g.pos n) i) (hu.h1 _).1).mpr ?_
    exact squeeze_zero (fun _ => lpNorm_nonneg) (fun n => he' n i)
      (by simpa using g.fine.mul tol_limit)
  exact pass g hg' hu S hz (fun n => (F n).sample) hs.spin (hs.mass hS) hs.kinetic (hs.normal hS)

end RoundDrop.TiltCost
