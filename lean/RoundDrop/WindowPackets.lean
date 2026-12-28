-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.WindowLower

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
variable {d : Dim} {j k : ℕ} {F : Tuple d j} {e : ℕ → ℝ}

/-- The first-axis plane wave derivative at the Fermi radius. -/
def frequency (d : Dim) := (Real.sqrt (kappaConst d) : ℂ) * Complex.I

def carrier (d : Dim) : Wave d →ₗ[ℂ] Jets d where
  toFun x := PiLp.single 2 (firstAxis d) (WithLp.toLp 2 (frequency d • x,0))
  map_add' x y := by
    rw [← PiLp.single_add]
    congr 1
    apply WithLp.ofLp_injective 2
    simp [smul_add, Prod.mk_add_mk]
  map_smul' z x := by
    apply PiLp.ext
    intro a
    apply WithLp.ofLp_injective 2
    by_cases ha : a = firstAxis d <;> simp [ha,smul_comm (frequency d) z]

lemma frequency_norm (d : Dim) : ‖frequency d‖ = Real.sqrt (kappaConst d) := by
  simp [frequency, Real.sqrt_nonneg]

lemma carrier_norm (x : Wave d) :
    ‖carrier d x‖ = Real.sqrt (kappaConst d) * ‖x‖ := by
  rw [← frequency_norm, ← norm_smul]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [carrier]

lemma along_carrier (x : Wave d) : along d (carrier d x) = frequency d • x := by
  change (carrier d x (firstAxis d)).fst = _
  simp [carrier,WithLp.fst]

lemma error_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : Fin k → E} {η : ℝ} (hη : 0 ≤ η) (h : ∀ i, ‖u i‖ ≤ η) (c : Coeff k) :
    ‖∑ i, c i • u i‖ ≤ (k * η) * ‖c‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, η * ‖c‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_smul,mul_comm]
      exact mul_le_mul (h i) (PiLp.norm_apply_le _ _) (norm_nonneg _) hη
    _ = _ := by simp [mul_assoc]

/-- Single packet tolerances. The two families need not use the same
region. The occupied coordinate map A uses the actual minimizing tuple. -/
def Packets (hf : Competitor (whole d) F) (k : ℕ) (η : ℝ) (inside : Bool) : Prop :=
  ∃ (u : Fin k → Wave d) (v : Fin k → Jets d), Orthonormal ℂ u ∧
    (∀ i, Realizes F (u i) (v i)) ∧
    (∀ i, ‖v i - carrier d (u i)‖ ≤ η) ∧
    (∀ i, if inside then ‖u i - U hf (A hf (u i))‖ ≤ η else ‖A hf (u i)‖ ≤ η)

def PacketSupply (d : Dim) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop,
    ∀ F : Tuple d j, ∀ hf : Minimizes (whole d) F, ∀ inside, Packets hf.1 k η inside

lemma residual_sum {η : ℝ} (hη : 0 ≤ η) {u : Fin k → Wave d} {v : Fin k → Jets d}
    (h : ∀ i, ‖v i - carrier d (u i)‖ ≤ η) (c : Coeff k) :
    ‖synth v c - carrier d (synth u c)‖ ≤ (k * η) * ‖c‖ := by
  simpa only [synth,LinearMap.coe_mk, AddHom.coe_mk,map_sum,map_smul,smul_sub,
    Finset.sum_sub_distrib] using error_sum hη h c

theorem packet_upper (hj : 2 ≤ j) (hf : Minimizes (whole d) F) (he : Levels F e)
    {η : ℝ} (hη : 0 < η) (ht : (k:ℝ) * η < 1/2) (h : Packets hf.1 k η false) :
    (∑ i ∈ Finset.range (j+k), e i) ≤ (∑ i ∈ Finset.range j, e i) +
      k * ((Real.sqrt (kappaConst d) + k*η) / (1-2*(k*η)))^2 := by
  obtain ⟨u,v,hu,hv,hd,ho⟩ := h
  refine upper_block hj hf he (synth u) (synth v) (synth_norm hu) (realizes_synth hv) ht ?_ ?_
  · intro c
    have ha := (norm_sub_norm_le _ _).trans (residual_sum hη.le hd c)
    rw [carrier_norm, synth_norm hu] at ha
    linarith only [ha]
  · intro c
    have hA (i) : ‖A hf.1 (u i)‖ ≤ η := ho i
    change ‖A hf.1 (∑ i, c i • u i)‖ ≤ _
    rw [map_sum]
    simp only [map_smul]
    exact error_sum hη.le hA c

theorem packet_lower (hj : k < j) (hf : Minimizes (whole d) F) (he : Levels F e)
    {η : ℝ} (hη : 0 < η) (ht : (k:ℝ) * η < 1)
    (hz : 0 ≤ Real.sqrt (kappaConst d) * (1-k*η) - k*η) (h : Packets hf.1 k η true) :
    (∑ i ∈ Finset.range (j-k), e i) + k * (Real.sqrt (kappaConst d) * (1-k*η) - k*η)^2 ≤
      ∑ i ∈ Finset.range j, e i := by
  obtain ⟨u,v,hu,hv,hd,ho⟩ := h
  rw [← frequency_norm] at hz ⊢
  refine lower_block hj hf he (synth u) (synth v) (synth_norm hu) (realizes_synth hv)
    ht (frequency d) hz ?_ ?_
  · intro c
    simpa only [map_sub,along_carrier] using (along_le _).trans (residual_sum hη.le hd c)
  · intro c
    have hA (i) : ‖u i - U hf.1 (A hf.1 (u i))‖ ≤ η := ho i
    change ‖(∑ i, c i • u i) - U hf.1 (A hf.1 (∑ i, c i • u i))‖ ≤ _
    simpa only [map_sum,map_smul,smul_sub,Finset.sum_sub_distrib] using error_sum hη.le hA c

lemma tolerances (d : Dim) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ (k:ℝ)*η < 1/2 ∧
      0 ≤ Real.sqrt (kappaConst d) * (1-k*η) - k*η ∧
      kappaConst d - δ ≤ (Real.sqrt (kappaConst d) * (1-k*η) - k*η)^2 ∧
      ((Real.sqrt (kappaConst d) + k*η) / (1-2*(k*η)))^2 ≤ kappaConst d + δ := by
  let r := Real.sqrt (kappaConst d)
  let f (x : ℝ) := r * (1-k*x) - k*x
  let g (x : ℝ) := (r+k*x)/(1-2*(k*x))
  have hr : 0 < r := Real.sqrt_pos.mpr (kappaConst_pos d)
  have hs : r^2 = kappaConst d := Real.sq_sqrt (kappaConst_pos d).le
  have hc : ContinuousAt f 0 := by unfold f; fun_prop
  have hg : ContinuousAt g 0 := by unfold g; fun_prop (disch := norm_num)
  have he : ∀ᶠ x : ℝ in 𝓝 0, (k:ℝ)*x < 1/2 ∧ 0 < f x ∧
      kappaConst d - δ < (f x)^2 ∧ (g x)^2 < kappaConst d + δ := by
    have hm : ContinuousAt (fun x : ℝ => (k:ℝ)*x) 0 := by fun_prop
    refine (hm.eventually (gt_mem_nhds (by norm_num : (k:ℝ)*0 < 1/2))).and ?_
    refine (hc.eventually (lt_mem_nhds (by simpa [f] using hr))).and
      (((hc.pow 2).eventually (lt_mem_nhds ?_)).and ((hg.pow 2).eventually (gt_mem_nhds ?_)))
    · simpa [f,hs] using sub_lt_self (kappaConst d) hδ
    · simpa [g,hs] using lt_add_of_pos_right (kappaConst d) hδ
  obtain ⟨η,hη,ht,hz,hl,hu⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,hη,ht,hz.le,hl.le,hu.le⟩

/-- Passage from individual near-edge packets to all fixed signed shifts.
The argument applies uniformly to every spectrum satisfying Levels. -/
theorem of_packets (h : PacketSupply d) : LevelLimit d := by
  intro z ε hε
  let k := z.natAbs + 1
  have hk : 1 ≤ k := by omega
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  let δ := ε / (2*k)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨η,hη,ht,hz,hl,hu⟩ := tolerances d k hδ
  filter_upwards [eventually_ge_atTop (k+1), h k hk η hη] with j hj hj'
  rintro e ⟨F,hf,he⟩
  have h₁ := packet_lower (by omega : k < j) hf he hη (by linarith) hz (hj' F hf true)
  have h₂ := packet_upper (by omega) hf he hη ht (hj' F hf false)
  have h₃ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hp.le)).trans h₁
  have h₄ := h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hp.le))
  refine (near_level he.1 hδ.le hk (by omega) h₃ h₄ (by omega) (by omega)).trans ?_
  exact (mul_div_cancel₀ ε (by positivity : (2:ℝ)*k ≠ 0)).le

end RoundDrop.SpectralWindow
