-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowModulate
public import RoundDrop.WindowResidual

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
variable {d : Dim} {j k : ℕ} {F : Tuple d j} {p : Direction} {B : Set (Space d)}
  {δ ε t : ℝ}

def slope (g : Fin d.toNat → Space d → Spinor) (s : Space d) := ∑ a, ‖g a s‖^2

/-- Unmodulated data on a region of local sea convergence. The derivative
cost here is the ordinary, unweighted Dirichlet integral. -/
structure Envelope (F : Tuple d j) (B : Set (Space d)) (p : Direction) (δ : ℝ)
    (f : Space d → Spinor) (g : Fin d.toNat → Space d → Spinor) : Prop where
  h1 : H1 (whole d) f g
  aligned : ∀ᵐ s ∂volume, project F s (f s) = f s
  inside : ∀ᵐ s ∂volume, s ∉ B → f s = 0
  slow : (∫ s, slope g s) ≤ δ
  spin : 1 - δ ≤ ∫ s, ‖pauliProject p (f s)‖^2

def Envelopes (F : Tuple d j) (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (B : Set (Space d)) (p : Direction) (_ : ‖p‖ = 1),
    LocalDistance (pureState F) B (seaForm p) (seaGradForm p) δ ∧
    ∃ (f : Fin k → Space d → Spinor) (g : Fin k → Fin d.toNat → Space d → Spinor)
      (h : ∀ i, Envelope F B p δ (f i) (g i)), Orthonormal ℂ (fun i => (h i).h1.1.toLp _)

lemma choose_frequency (d : Dim) (ht : 0 < t) (hb : t ≤ Real.sqrt (kappaConst d)) (inside : Bool) :
    ∃ q : Space d, ‖q - edge d‖ = t ∧
      if inside then ‖q‖ + t ≤ Real.sqrt (kappaConst d)
      else Real.sqrt (kappaConst d) + t ≤ ‖q‖ := by
  let r := Real.sqrt (kappaConst d)
  have he : ‖axis (d := d) (firstAxis d)‖ = 1 := by simp [axis]
  cases inside
  · refine ⟨(r+t) • axis (firstAxis d),?_,?_⟩
    · rw [edge,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
      simp [r,ht.le]
    simp only [Bool.false_eq_true,↓reduceIte,norm_smul,he,mul_one,Real.norm_eq_abs,
      abs_of_pos (add_pos (Real.sqrt_pos.mpr (kappaConst_pos d)) ht),r,le_refl]
  · refine ⟨(r-t) • axis (firstAxis d),?_,?_⟩
    · rw [edge,← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
      simp [r,ht.le]
    simp [r,norm_smul,he,abs_of_nonneg (sub_nonneg.mpr hb)]

lemma aligned_integrable {f : Space d → Spinor} (hf : Competitor (whole d) F)
    (hl : MemLp f 2 volume) (ha : ∀ᵐ s ∂volume, project F s (f s) = f s) :
    Integrable f volume := by
  have : IsFiniteMeasure (volume.restrict (phase F)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hf.2.1.lt_top⟩
  have hi := ((hl.mono_measure (Measure.restrict_le_self (s := phase F))).integrable one_le_two)
  apply ((integrable_indicator_iff₀ (tuple_phase hf)).mpr hi).congr
  filter_upwards [ha] with s hs
  by_cases hm : s ∈ phase F
  · exact Set.indicator_of_mem hm _
  rw [Set.indicator_of_notMem hm,← hs]
  simp [project,zero_off_phase F hm]

/-- Produce both families with one choice of the envelope error.
The shift t controls the momentum distance to the edge. -/
theorem modulated_packets (hj : 1 ≤ j) (hf : Minimizes (whole d) F)
    (ht : 0 < t) (hb : t ≤ Real.sqrt (kappaConst d)) (hε : 0 < ε)
    (hδ : δ ≤ ε^2/4) (hδ' : δ ≤ t^2 * (ε^2/4)) (ht' : t ≤ ε/2)
    (h : Envelopes F k δ) (inside : Bool) : Packets hf.1 k ε inside := by
  obtain ⟨B,p,hp,hl,f,g,he,ho⟩ := h
  obtain ⟨q,hq,hside⟩ := choose_frequency d ht hb inside
  let u (i) := mode q (f i)
  let v (i) := modeGrad q (f i) (g i)
  have hu (i) : H1 (whole d) (u i) (v i) := mode_h1 q (he i).h1
  let X (i) : Wave d := (hu i).1.toLp _
  have hX : Orthonormal ℂ X := mode_ortho (fun i => (he i).h1.1) ho q
  have hA (i) : ∀ᵐ s ∂volume, project F s (u i s) = u i s := by
    filter_upwards [(he i).aligned] with s hs
    simp only [u,mode,proj_smul,hs]
  have hV (i) : (∫ s, errorAt q (u i) (v i) s) ≤ δ := by
    simp only [u,v,mode_error]
    exact (he i).slow
  refine ⟨X,fun i => derivatives hf.1 (hu i), hX,fun i => realizes_derivatives hf.1 (hu i) (hA i),
    fun i => ?_,fun i => ?_⟩
  · have hn : (∫ s, ‖u i s‖^2) = 1 := by
      rw [← wave_norm (v := X i) (hu i).1.coeFn_toLp,hX.1,one_pow]
    apply le_of_sq_le_sq _ hε.le
    refine (graph_error hf.1 (hu i) (hA i)).trans ((change_center (hu i) q (edge d) hn).trans ?_)
    rw [hq]
    linarith only [hV i,hδ,pow_le_pow_left₀ ht.le ht' 2]
  · have hs : ∀ᵐ s ∂volume, s ∉ B → X i s = 0 := by
      have hw : ⇑(X i) =ᵐ[volume] u i := (hu i).1.coeFn_toLp
      filter_upwards [hw,(he i).inside] with s h₁ h₂
      intro hm
      simp [h₁,u,mode,h₂ hm]
    obtain ⟨R,hR⟩ := supported hj hf (hA i)
    obtain ⟨hi,hval⟩ := spread_eq (hu i) hR q
    obtain ⟨hi',hval'⟩ := spin_mass_eq p (hu i).1 (aligned_integrable hf.1 (hu i).1 (hA i))
    have hl' : LocalDistance (pureState F) B (seaForm p) (seaGradForm p) (ε^2/4) := by
      obtain ⟨a,b,h₁,h₂,h₃⟩ := hl
      exact ⟨a,b,h₁.trans hδ,h₂,h₃⟩
    have hm : 1-ε^2/4 ≤ ∫ ξ, spinMass p (X i) ξ := by
      refine le_trans ?_ hval'.symm.le
      simp only [u,pol_mode]
      exact (sub_le_sub_left hδ _).trans (he i).spin
    have hσ := sea_overlap hf.1 hl' (hX.1 i) hs ht hp hi
      (hval.trans_le ((hV i).trans hδ')) hi' hm inside hside
    have hsmall : 3 * (ε^2/4) ≤ ε^2 := by nlinarith
    cases inside <;> exact le_of_sq_le_sq (hσ.trans hsmall) hε.le

def SlowEnvelopes (d : Dim) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
    ∀ F : Tuple d j, Minimizes (whole d) F → Envelopes F k δ

theorem packets_of_slow (h : SlowEnvelopes d) : PacketSupply d := by
  intro k hk ε hε
  let t := min (ε/2) (Real.sqrt (kappaConst d))
  have ht : 0 < t := lt_min (half_pos hε) (Real.sqrt_pos.mpr (kappaConst_pos d))
  let δ := min (ε^2/4) (t^2 * (ε^2/4))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop 1,h k hk δ hδ] with j hj h'
  exact fun F hf => modulated_packets hj hf ht (min_le_right _ _) hε (min_le_left _ _)
    (min_le_right _ _) (min_le_left _ _) (h' F hf)

theorem of_envelopes (h : SlowEnvelopes d) : LevelLimit d := of_packets (packets_of_slow h)

end RoundDrop.SpectralWindow
