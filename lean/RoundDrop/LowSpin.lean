-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace RoundDrop

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

private lemma memLp_star_smul_single {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℂ} (hg : MemLp g 2 μ) (a : Fin 2) :
    MemLp (fun x => star (g x) • EuclideanSpace.single a (1 : ℂ)) 2 μ :=
  MemLp.smul (p := 2) (q := ∞) (r := 2) hg.star
    (memLp_top_const (EuclideanSpace.single a (1 : ℂ)))

private lemma integrable_smul_L2 {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {g : X → ℂ} {f : X → E}
    (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun x => g x • f x) μ :=
  memLp_one_iff_integrable.mp (MemLp.smul (p := 2) (q := 2) (r := 1) hg hf)

private lemma norm_toLp_sq_eq_integral (𝕜 : Type*) [RCLike 𝕜] {X E : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f : X → E}
    (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow,
    ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), L2.inner_def, ← integral_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  change ⟪(hf.toLp f) x, (hf.toLp f) x⟫_𝕜 = ((‖f x‖ ^ 2 : ℝ) : 𝕜)
  rw [hx, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), RCLike.ofReal_pow]

private lemma inner_toLp_eq_integral_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ} {G : Fin m → X → EuclideanSpace ℂ (Fin 2)} (hG : ∀ i, MemLp (G i) 2 μ)
    {P : X → EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (ha : ∀ᵐ x ∂μ, ∀ i v, ⟪P x v, G i x⟫_ℂ = ⟪v, G i x⟫_ℂ)
    {g : X → ℂ} (hg : MemLp g 2 μ) (a : Fin 2)
    (hVa : MemLp (fun x => P x (star (g x) • EuclideanSpace.single a 1)) 2 μ)
    (i : Fin m) :
    ⟪hVa.toLp (fun x => P x (star (g x) • EuclideanSpace.single a 1)), (hG i).toLp (G i)⟫_ℂ =
      (∫ x, g x • G i x ∂μ) a := by
  have h_ae :
      (fun x => ⟪(hVa.toLp (fun x => P x (star (g x) • EuclideanSpace.single a 1))) x,
        ((hG i).toLp (G i)) x⟫_ℂ) =ᵐ[μ]
      (fun x => ⟪EuclideanSpace.single a (1 : ℂ), g x • G i x⟫_ℂ) := by
    filter_upwards [hVa.coeFn_toLp, (hG i).coeFn_toLp, ha] with x hxV hxG hax
    change ⟪(hVa.toLp _) x, ((hG i).toLp (G i)) x⟫_ℂ =
      ⟪EuclideanSpace.single a (1 : ℂ), g x • G i x⟫_ℂ
    rw [hxV, hxG]
    change ⟪P x (star (g x) • EuclideanSpace.single a (1 : ℂ)), G i x⟫_ℂ =
      ⟪EuclideanSpace.single a (1 : ℂ), g x • G i x⟫_ℂ
    rw [hax i (star (g x) • EuclideanSpace.single a (1 : ℂ)),
      inner_smul_left, starRingEnd_apply, star_star, inner_smul_right]
  rw [L2.inner_def, integral_congr_ae h_ae,
    integral_inner (𝕜 := ℂ) (integrable_smul_L2 hg (hG i)) (EuclideanSpace.single a (1 : ℂ)),
    EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma bessel_channel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ} {G : Fin m → X → EuclideanSpace ℂ (Fin 2)}
    (hG : ∀ i, MemLp (G i) 2 μ)
    (ho : Orthonormal ℂ (fun i => (hG i).toLp (G i)))
    {P : X → EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (ha : ∀ᵐ x ∂μ, ∀ i v, ⟪P x v, G i x⟫_ℂ = ⟪v, G i x⟫_ℂ)
    {g : X → ℂ} (hg : MemLp g 2 μ) (a : Fin 2)
    (hVa : MemLp (fun x => P x (star (g x) • EuclideanSpace.single a 1)) 2 μ) :
    (∑ i, ‖(∫ x, g x • G i x ∂μ) a‖ ^ 2) ≤
      ∫ x, ‖P x (star (g x) • EuclideanSpace.single a 1)‖ ^ 2 ∂μ := by
  calc
    (∑ i, ‖(∫ x, g x • G i x ∂μ) a‖ ^ 2)
      = ∑ i, ‖⟪(hG i).toLp (G i),
          hVa.toLp (fun x => P x (star (g x) • EuclideanSpace.single a 1))⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_inner_symm, inner_toLp_eq_integral_apply hG ha hg a hVa i]
    _ ≤ ‖hVa.toLp (fun x => P x (star (g x) • EuclideanSpace.single a 1))‖ ^ 2 :=
        ho.sum_inner_products_le
          (x := hVa.toLp (fun x => P x (star (g x) • EuclideanSpace.single a 1)))
          (s := Finset.univ)
    _ = ∫ x, ‖P x (star (g x) • EuclideanSpace.single a 1)‖ ^ 2 ∂μ :=
        norm_toLp_sq_eq_integral ℂ hVa

/-- Bessel bound with one spin channel instead of two. -/
theorem low_spin {X : Type} [MeasurableSpace X] (μ : Measure X)
    {m : ℕ} (G : Fin m → X → EuclideanSpace ℂ (Fin 2))
    (hG : ∀ i, MemLp (G i) 2 μ)
    (ho : Orthonormal ℂ (fun i => (hG i).toLp (G i)))
    (P : X → EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (hp : ∀ v : X → EuclideanSpace ℂ (Fin 2), MemLp v 2 μ →
      MemLp (fun x => P x (v x)) 2 μ)
    (ha : ∀ᵐ x ∂μ, ∀ i v, ⟪P x v, G i x⟫_ℂ = ⟪v, G i x⟫_ℂ)
    (hb : ∀ᵐ x ∂μ, ∀ c : ℂ, (∑ a : Fin 2, ‖P x (c • EuclideanSpace.single a 1)‖^2) ≤ ‖c‖^2)
    (g : X → ℂ) (hg : MemLp g 2 μ) :
    (∑ i, ‖∫ x, g x • G i x ∂μ‖ ^ 2) ≤ ∫ x, ‖g x‖^2 ∂μ := by
  have hV : ∀ a : Fin 2, MemLp (fun x => P x (star (g x) • EuclideanSpace.single a 1)) 2 μ :=
    fun a => hp _ (memLp_star_smul_single hg a)
  have hV_int : ∀ a : Fin 2,
      Integrable (fun x => ‖P x (star (g x) • EuclideanSpace.single a 1)‖ ^ 2) μ :=
    fun a => (hV a).integrable_norm_pow (p := 2) (by decide)
  have hg_int : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    hg.integrable_norm_pow (p := 2) (by decide)
  calc
    (∑ i, ‖∫ x, g x • G i x ∂μ‖ ^ 2)
      = ∑ i, ∑ a : Fin 2, ‖(∫ x, g x • G i x ∂μ) a‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => EuclideanSpace.norm_sq_eq _
    _ = ∑ a : Fin 2, ∑ i, ‖(∫ x, g x • G i x ∂μ) a‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ a : Fin 2, ∫ x, ‖P x (star (g x) • EuclideanSpace.single a 1)‖ ^ 2 ∂μ :=
        Finset.sum_le_sum fun a _ => bessel_channel hG ho ha hg a (hV a)
    _ = ∫ x, (∑ a : Fin 2, ‖P x (star (g x) • EuclideanSpace.single a 1)‖ ^ 2) ∂μ :=
        (integral_finsetSum Finset.univ fun a _ => hV_int a).symm
    _ ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
        refine integral_mono_ae
          (integrable_finsetSum Finset.univ fun a _ => hV_int a) hg_int ?_
        filter_upwards [hb] with x hbx
        change (∑ a : Fin 2, ‖P x (star (g x) • EuclideanSpace.single a 1)‖ ^ 2) ≤ ‖g x‖ ^ 2
        rw [← norm_star (g x)]
        exact hbx (star (g x))

end RoundDrop
