-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowForm
public import RoundDrop.FourierH1

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped FourierTransform
variable {d : Dim} {j : ℕ} {F : Tuple d j}

/-- The compact weak derivative formula in the L² Fourier representation.
Both representatives can be cut off by the same bump. -/
lemma symbol {f g : Space d → Spinor} {a : Fin d.toNat} {R : ℝ}
    (h : ∀ᵐ s ∂volume, R ≤ ‖s‖ → f s = 0)
    (hw : WeakPartial (axis a) f g) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∀ᵐ ξ ∂volume, (𝓕 (hg.toLp g) : Wave d) ξ =
      -((↑(-2 * Real.pi * ξ a : ℝ) * Complex.I : ℂ) • (𝓕 (hf.toLp f) : Wave d) ξ) := by
  let b : ContDiffBump (0 : Space d) :=
    ⟨max 1 R, max 1 R + 1, lt_max_of_lt_left one_pos, lt_add_one _⟩
  have hb : R ≤ b.rIn := le_max_right _ _
  have hz : ∀ᵐ s ∂volume, R < ‖s‖ → g s = 0 := by
    have ho : IsOpen {s : Space d | R < ‖s‖} := isOpen_lt continuous_const continuous_norm
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hw.2.1.locallyIntegrableOn _)
    intro φ hφ hc hs
    rw [hw.2.2 φ hφ hc, neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [h] with s h'
    by_cases hm : s ∈ tsupport φ
    · simp [h' (le_of_lt (hs hm))]
    · simp [fderiv_of_notMem_tsupport ℝ hm]
  have cut (u : Space d → Spinor) (hu : ∀ᵐ s ∂volume, R < ‖s‖ → u s = 0) :
      (fun s => b s • u s) =ᵐ[volume] u := by
    filter_upwards [hu] with s hs
    by_cases hp : R < ‖s‖
    · simp [hs hp]
    · have hm : s ∈ Metric.closedBall (0 : Space d) b.rIn := by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (not_lt.mp hp).trans hb
      simp [b.one_of_mem_closedBall hm]
  have h₁ := cut f (h.mono fun _ hs ht => hs ht.le)
  have h₂ := cut g hz
  have hfi := (hw.1.integrable_smul_left_of_hasCompactSupport
    b.continuous b.hasCompactSupport).congr h₁
  have hgi := (hw.2.1.integrable_smul_left_of_hasCompactSupport
    b.continuous b.hasCompactSupport).congr h₂
  filter_upwards [Plancherel.forward_ae hfi hf,Plancherel.forward_ae hgi hg] with ξ hx hy
  rw [hx,hy,← Real.fourier_congr_ae h₂ ξ,compact_weak_symbol h hw b hb]

lemma proj_inner (F : Tuple d j) (s : Space d) (u v : Spinor) :
    ⟪project F s u,v⟫_ℂ = ⟪u,project F s v⟫_ℂ := by
  simp only [project,inner_smul_left,inner_smul_right,sum_inner,inner_sum,map_inv₀,
    Complex.conj_ofReal, inner_conj_symm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma supported (hj : 1 ≤ j) (hf : Minimizes (whole d) F) {f : Space d → Spinor}
    (ha : ∀ᵐ s ∂volume, project F s (f s) = f s) :
    ∃ R : ℝ, ∀ᵐ s ∂volume, R ≤ ‖s‖ → f s = 0 := by
  obtain ⟨R,hR⟩ := bounded_region hj hf
  refine ⟨R,?_⟩
  filter_upwards [ha,hR] with s hs hr
  intro ht
  have hn : s ∉ phase F := fun h => (hr h).not_ge ht
  rw [← hs]
  simp [project,zero_off_phase F hn]

/-- On the constrained line the projected derivative is skew symmetric.
Testing against a packet will only require L² control of its projection,
without passing to gradients of weak limits of projected packets. -/
theorem parts (hj : 1 ≤ j) (hf : Minimizes (whole d) F)
    {x u : Wave d} {y v : Jets d} (hx : Realizes F x y) (hu : Realizes F u v)
    (a : Fin d.toNat) : ⟪(y a).fst,u⟫_ℂ = -⟪x,(v a).fst⟫_ℂ := by
  obtain ⟨f,g,hs,hx,hp,hy⟩ := hx
  obtain ⟨p,q,ht,hu,hr,hv⟩ := hu
  obtain ⟨R,hR⟩ := supported hj hf hp
  obtain ⟨S,hS⟩ := supported hj hf hr
  have h₁ := symbol (a := a) hR (g := g a) (hs.2 a).2 hs.1 (hs.2 a).1
  have h₂ := symbol (a := a) hS (g := q a) (ht.2 a).2 ht.1 (ht.2 a).1
  let X : Wave d := hs.1.toLp f
  let P : Wave d := ht.1.toLp p
  let G : Wave d := (hs.2 a).1.toLp (g a)
  let Q : Wave d := (ht.2 a).1.toLp (q a)
  have hG : ⇑G =ᵐ[volume] g a := (hs.2 a).1.coeFn_toLp
  have hP : ⇑P =ᵐ[volume] p := ht.1.coeFn_toLp
  have hX : ⇑X =ᵐ[volume] f := hs.1.coeFn_toLp
  have hQ : ⇑Q =ᵐ[volume] q a := (ht.2 a).1.coeFn_toLp
  have he : ⟪(y a).fst,u⟫_ℂ = ⟪G,P⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hy a).1,hu,hr,hG,hP] with s h h' h'' hg ht'
    rw [h,h',hg,ht',proj_inner,h'']
  have he' : ⟪x,(v a).fst⟫_ℂ = ⟪X,Q⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hv a).1,hx,hp,hQ,hX] with s h h' h'' hq hs'
    rw [h,h',hq,hs',← proj_inner,h'']
  rw [he,he',← Lp.inner_fourier_eq G P,← Lp.inner_fourier_eq X Q,
    MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [h₁,h₂] with ξ h h'
  dsimp only [G,P,X,Q]
  rw [h,h']
  have htwo : starRingEnd ℂ 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
  simp [inner_smul_left,inner_smul_right,htwo]

end RoundDrop.SpectralWindow
