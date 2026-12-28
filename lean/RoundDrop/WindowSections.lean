-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowCut

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Ortho
variable {d : Dim} {j k : ℕ} {F : Tuple d j} {B : Set (Space d)} {p : Direction}
  {b : Space d → ℝ} {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
  {M δ η : ℝ}

lemma normalize (hB : Function.support b ⊆ B)
    (ha : ∀ᵐ s ∂volume, project F s (f s) = f s)
    (hw : H1 (whole d) (cut b f) (cutGrad b f g))
    {m : ℝ} (he : (∫ s, ‖cut b f s‖^2) = m) (hm' : 0 < m)
    (hk : (∫ s, slope (cutGrad b f g) s) ≤ δ*m)
    (hl : (1-δ)*m ≤ ∫ s, ‖pauliProject p (cut b f s)‖^2) :
    ∃ (u : Space d → Spinor) (v : Fin d.toNat → Space d → Spinor),
      Envelope F B p δ u v ∧ (∫ s, ‖u s‖^2) = 1 ∧ Function.support u ⊆ Function.support b := by
  let w := cut b f
  let r := cutGrad b f g
  let z : ℂ := (Real.sqrt m : ℂ)⁻¹
  have hz : ‖z‖^2 = m⁻¹ := by
    rw [show z = (Real.sqrt m : ℂ)⁻¹ from rfl,norm_inv,inv_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt hm'.le]
  let u (s) := z • w s
  let v (a s) := z • r a s
  have hsup : Function.support u ⊆ Function.support b := by
    intro s hs₀ hh
    exact hs₀ (by simp [u,w,cut,show b s = 0 from hh])
  refine ⟨u,v,⟨⟨hw.1.const_smul z,fun a => ⟨(hw.2 a).1.const_smul z,weak_smul (hw.2 a).2 z⟩⟩,
    ?_,?_,?_,?_⟩,?_,hsup⟩
  · filter_upwards [ha] with s hs₀
    simp only [u,w,cut,proj_smul,RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal,hs₀]
  · exact Eventually.of_forall fun s hs₀ => Classical.byContradiction fun hn => hs₀ (hB (hsup hn))
  · have he (s) : slope v s = m⁻¹ * slope r s := by
      simp only [slope,v,norm_smul,mul_pow,hz,Finset.mul_sum]
    simp_rw [he]
    rw [integral_const_mul,inv_mul_le_iff₀ hm',mul_comm]
    exact hk
  · have he (s) : ‖pauliProject p (u s)‖^2 = m⁻¹ * ‖pauliProject p (w s)‖^2 := by
      change ‖pol p (z • w s)‖^2 = m⁻¹ * ‖pol p (w s)‖^2
      rw [map_smul,norm_smul,mul_pow,hz]
    simp_rw [he]
    rw [integral_const_mul,le_inv_mul_iff₀ hm',mul_comm]
    exact hl
  · simp only [u,norm_smul,mul_pow,hz,integral_const_mul]
    exact (congrArg (m⁻¹ * ·) he).trans (inv_mul_cancel₀ hm'.ne')

/-- Normalize one cut section. Its support stays in the chosen scalar
cutoff, so separately normalized translates remain orthogonal. -/
theorem normalized_cut (hδ : 0 < δ) (hM : 0 < M) (h₁ : η ≤ M/2) (h₂ : η ≤ δ*M/8)
    (hb : Bump B (δ/8) M b) (hp : ‖p‖ = 1) (hB : MeasurableSet B) (hfin : volume B ≠ ⊤)
    (h : SectionOn F B p η f g) :
    ∃ (u : Space d → Spinor) (v : Fin d.toNat → Space d → Spinor),
      Envelope F B p δ u v ∧ (∫ s, ‖u s‖^2) = 1 ∧ Function.support u ⊆ Function.support b := by
  let w := cut b f
  let r := cutGrad b f g
  let m := ∫ s, ‖w s‖^2
  have hw : H1 (whole d) w r := cut_h1 hb h.h1
  obtain ⟨hs,hs',hm⟩ := cut_spin hb hp hB hfin h
  have hlo : M/2 ≤ m := le_trans (by linarith only [h₁] : M/2 ≤ M-η) (hs.trans hs')
  have hm' : 0 < m := (half_pos hM).trans_le hlo
  have hk : (∫ s, slope r s) ≤ δ*m := by
    have ht : (∫ s, slope r s) ≤ 2*η + 2*(δ/8*M) := cut_cost hb hB h
    linarith only [ht,h₂,mul_le_mul_of_nonneg_left hlo hδ.le]
  have hl : (1-δ)*m ≤ ∫ s, ‖pauliProject p (w s)‖^2 := by
    have hη : η ≤ δ*m := by linarith only [h₂,mul_le_mul_of_nonneg_left hlo hδ.le,mul_pos hδ hM]
    change m ≤ M at hm
    refine le_trans ?_ hs
    linarith only [hm,hη]
  exact normalize hb.inside h.aligned hw rfl hm' hk hl

lemma disjoint_ortho {u : Fin k → Space d → Spinor} (hu : ∀ i, MemLp (u i) 2 volume)
    (hn : ∀ i, (∫ s, ‖u i s‖^2) = 1)
    (hd : Pairwise fun i l => Disjoint (Function.support (u i)) (Function.support (u l))) :
    Orthonormal ℂ (fun i => (hu i).toLp _) := by
  rw [orthonormal_iff_ite]
  intro i l
  by_cases h : i = l
  · subst l
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow,wave_norm (hu i).coeFn_toLp,hn,Complex.ofReal_one]
  rw [ite_eq_right h,MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [(hu i).coeFn_toLp,(hu l).coeFn_toLp] with s hi hl
  rw [hi,hl,Pi.zero_apply]
  by_cases hz : u i s = 0
  · rw [hz,inner_zero_left]
  have hz' : u l s = 0 := Classical.byContradiction fun hn' => Set.disjoint_left.mp (hd h) hz hn'
  rw [hz',inner_zero_right]

/-- Open local input for Lemma 7.1. For every fixed radius and tolerance,
one ball has local sea convergence and one bounded, almost constant
section in the minimizing line. No eigenvalue or packet estimates enter. -/
def SeaBalls (d : Dim) : Prop :=
  ∀ R η : ℝ, 0 < R → 0 < η → ∀ᶠ j : ℕ in atTop,
    ∀ F : Tuple d j, Minimizes (whole d) F →
    ∃ (y : Space d) (p : Direction), ‖p‖ = 1 ∧
      LocalDistance (pureState F) (Metric.ball y R) (seaForm p) (seaGradForm p) η ∧
      ∃ f g, SectionOn F (Metric.ball y R) p η f g

theorem slow_of_sea_balls (h : SeaBalls d) : SlowEnvelopes d := by
  intro k _ δ hδ
  obtain ⟨R,M,hR,hM,hb⟩ := wide_bump d (by positivity : 0 < δ/8)
  obtain ⟨W,hW,hx⟩ := separated d k hR
  let η := min δ (min (M/2) (δ*M/8))
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ M/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : η ≤ δ*M/8 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [h W η hW hη] with j hj
  intro F hf
  obtain ⟨y,p,hp,hl,f,g,hfg⟩ := hj F hf
  obtain ⟨x,hx',hd⟩ := hx y
  choose b hb' using fun i => hb (x i)
  have hu (i) : Bump (Metric.ball y W) (δ/8) M (b i) :=
    { hb' i with inside := (hb' i).inside.trans (hx' i) }
  choose u v he hn hs using fun i =>
    normalized_cut hδ hM h₁ h₂ (hu i) hp measurableSet_ball measure_ball_ne_top hfg
  refine ⟨Metric.ball y W,p,hp,?_,u,v,he,disjoint_ortho (fun i => (he i).h1.1) hn ?_⟩
  · obtain ⟨t,a,ht,hq,hq'⟩ := hl
    exact ⟨t,a,ht.trans (min_le_left _ _),hq,hq'⟩
  · exact fun i l hil => (hd hil).mono ((hs i).trans (hb' i).inside) ((hs l).trans (hb' l).inside)

/-- The first assertion of Lemma 7.1 from its local analytic input.
The variational transfer uses only the defining infima of sums. -/
theorem levelLimit_of_sea_balls (h : SeaBalls d) : LevelLimit d :=
  of_envelopes (slow_of_sea_balls h)

end RoundDrop.SpectralWindow
