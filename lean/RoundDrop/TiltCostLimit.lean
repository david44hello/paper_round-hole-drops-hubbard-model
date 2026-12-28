-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostNormal

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open HubbardRegion.Discrete

variable {u : Orbitals d} {S : Finset ℕ} {g : TiltCost.Mesh}

lemma block_limit (g : TiltCost.Mesh) (f : ℕ → ℕ → ℝ) (L : ℝ)
    (h : ∀ s : ℕ → ℕ, (∀ n, Valid 1 (g.s n) (s n)) →
      Tendsto (fun n => f n (s n)) atTop (𝓝 L)) :
    Tendsto (fun n => blockAverage 1 (g.s n) (f n)) atTop (𝓝 L) := by
  choose lo hlo h₁ using fun n => choose_step le_rfl (g.start n) (f n)
  choose hi hhi h₂ using fun n => choose_step le_rfl (g.start n) (fun k => -f n k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h lo hlo) (h hi hhi) h₁ (fun n => ?_)
  have hn := h₂ n
  rw [show blockAverage 1 (g.s n) (fun k => -f n k) = -blockAverage 1 (g.s n) (f n) by
    simpa using block_scale 1 (g.s n) (-1) (f n)] at hn
  exact neg_le_neg_iff.mp hn

def index (S : Finset ℕ) (i : Fin S.card) := (S.equivFin.symm i).val

lemma reindex (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin S.card, f (index S i) = ∑ i ∈ S, f i :=
  (Equiv.sum_comp S.equivFin.symm (fun i : S => f i.val)).trans (Finset.sum_coe_sort S f)

lemma orbital_mass (hu : u.IsState) {i : ℕ} (hi : 0 < u.ν i) :
    (∫ x, ‖u.G i x‖^2) = 1 := by
  have h := integral_re (Ortho.pairing (hu.h1 i).1 (hu.h1 i).1)
  change (∫ x, RCLike.re ⟪u.G i x,u.G i x⟫_ℂ) =
    RCLike.re (∫ x, ⟪u.G i x,u.G i x⟫_ℂ) at h
  rw [hu.gram i i hi hi,ite_eq_left rfl] at h
  simpa only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,RCLike.re_to_complex,Complex.ofReal_re,Complex.one_re] using h

def angular (u : Orbitals d) (i : ℕ) (a : Fin d.toNat) :=
  ∫ x, ‖u.grad i a x - u.P x (u.grad i a x)‖^2

lemma perp_eq (hu : u.IsState) (i : ℕ) : perp u i = ∑ a, angular u i a := by
  refine integral_finsetSum _ fun a _ => ?_
  have h : MemLp (u.grad i a) 2 volume := ((hu.h1 i).2 a).1
  exact (h.sub (hu.projected h)).integrable_norm_pow (p := 2) (by decide)

lemma angular_neg (u : Orbitals d) (i : ℕ) (a : Fin d.toNat) :
    (∫ x, ‖(-u.grad i a) x - u.P x ((-u.grad i a) x)‖^2) = angular u i a := by
  have he (x) (v : Spinor) : u.P x (-v) = -u.P x v := by
    by_cases hx : x ∈ u.occupied
    · simpa [Orbitals.P,hx] using Smooth.proj_real (u.spin x) (-1) v
    simp [Orbitals.P,hx]
  apply integral_congr_ae
  filter_upwards with x
  rw [Pi.neg_apply,he,neg_sub_neg,norm_sub_rev]

/-- Approximation only of the unprojected spinors and magnetization.
Uniformity in the block is stated using arbitrary sequences of lengths. -/
structure Samples (g : TiltCost.Mesh) (u : Orbitals d) (hu : u.IsState)
    (S : Finset ℕ) (F : ℕ → Family d S.card) : Prop where
  spin : Tendsto (fun n => (F n).sample.field (g.pos n)) atTop (𝓝 (hu.magnet_bound.toLp _))
  values : ∀ i, StrongL2 volume (fun n => (F n).wave (g.R n) i) (u.G (index S i))
  slopes : ∀ i a (s : ℕ → ℕ), (∀ n, Valid 1 (g.s n) (s n)) →
    StrongL2 volume (fun n => (F n).slope (g.R n) i (s n) (Family.step a (s n)))
      (u.grad (index S i) a) ∧
    StrongL2 volume (fun n => (F n).slope (g.R n) i (s n) (-(Family.step a (s n))))
      (-u.grad (index S i) a)

namespace Samples

variable {hu : u.IsState} {F : ℕ → Family d S.card}
    (h : Samples g u hu S F) (hS : ∀ i ∈ S, 0 < u.ν i)
include h

include hS in
theorem mass :
    Tendsto (fun n => (F n).sample.mass) atTop (𝓝 (S.card:ℝ)) := by
  have hl (i : Fin S.card) : Tendsto (fun n => ∫ x, ‖(F n).wave (g.R n) i x‖^2)
      atTop (𝓝 1) := by
    rw [← orbital_mass hu (hS _ (S.equivFin.symm i).property)]
    exact Touch.strong_sq (h.values i) (fun n => (F n).wave_mem (g.pos n) i) (hu.h1 _).1
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hl i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  exact ht.congr (fun n => ((F n).mass_eq (g.pos n)).symm)

theorem kinetic :
    Tendsto (fun n => (F n).sample.kinetic (g.R n) (g.s n)) atTop
      (𝓝 (∑ i ∈ S, u.gradEnergy i)) := by
  rw [← reindex]
  unfold Orbitals.gradEnergy
  rw [Finset.sum_comm]
  simp_rw [fun n => (F n).kinetic_eq (g.pos n) (g.s n)]
  refine tendsto_finsetSum _ fun a _ => block_limit g _ _ ?_
  intro s hs
  exact tendsto_finsetSum _ fun i _ => Touch.strong_sq (h.slopes i a s hs).1
    (fun n => (F n).slope_mem (g.pos n) i _ _) ((hu.h1 _).2 a).1

include hS in
theorem normal :
    Tendsto (fun n => (F n).sample.normal (g.R n) (g.s n)) atTop
      (𝓝 (∑ i ∈ S, perp u i)) := by
  rw [← reindex]
  simp_rw [perp_eq hu]
  rw [Finset.sum_comm]
  simp_rw [fun n => (F n).normal_eq (g.pos n) (g.s n)]
  refine tendsto_finsetSum _ fun a _ => block_limit g _ _ ?_
  intro s hs
  refine tendsto_finsetSum _ fun i _ => ?_
  have hz := grad_off hu (hS _ (S.equivFin.symm i).property) a
  have hw : MemLp (u.grad (index S i) a) 2 volume := ((hu.h1 _).2 a).1
  obtain ⟨h₁,h₂⟩ := h.slopes i a s hs
  have ht := dirCost_limit hu h.spin hw hz i s (fun n => Family.step a (s n)) h₁
  have ht' := dirCost_limit hu h.spin hw.neg
    (hz.mono (fun x hx ho => congrArg Neg.neg (hx ho) |>.trans neg_zero))
    i s (fun n => -(Family.step a (s n))) h₂
  rw [angular_neg] at ht'
  have hl := (ht.div_const 2).add (ht'.div_const 2)
  simpa only [angular,add_halves] using hl

end Samples

end RoundDrop.TiltCost
