-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpinFramePartition

@[expose] public section
noncomputable section
namespace RoundDrop.SpinFrame

open HubbardCoexistence HubbardFerro HubbardRegion HubbardRegion.Pieces
open MeasureTheory Filter Topology Set NNReal
open scoped ENNReal InnerProductSpace ContDiff BigOperators

/-!
# Analytic Fermi-sea and operator part of Lemma 3.1 (kept separate)

This module isolates the analytic Fermi-sea / operator ingredients of Lemma 3.1 from the
geometric spin-frame construction in `RoundDrop.SpinFramePatch` and the partition-of-unity
gradient decoupling in `RoundDrop.SpinFramePartition`:

1. **Abstract zero-current sea reduction**: For any local particle density `ρ` and kinetic
   density `t` of a modulated Fermi sea `∑_k f_k Γ_F f_k*` with parameters `(ρ_F, τ_F, κ, a)`
   satisfying `0 ≤ ρ_F` and `τ_F - κ ρ_F + a ≤ 0`, the partition-of-unity bound of
   `SpinFramePartition` immediately yields `ρ(x) = ρ_F ψ(x)²` and Equation (3.2) of Lemma 3.1:
   `t(x) - κ ρ(x) + a ψ(x)² ≤ ρ_F (|∇ψ(x)|² + (1/3) ψ(x)² |∇n(x)|² + ψ(x)² ∑_k |∇θ_k(x)|²)`.
2. **`L²` operator domination**: Integrating the fibrewise quadratic form over `Space d` yields
   `∫ x, ∑_k θ_k(x)² |⟪χ_k(x), h(x)⟫|² = ∫ x in D, Re ⟪h(x), P_{n(x)} h(x)⟫`, giving
   `0 ≤ Γ' ≤ (1/2) 1_D (1 + n · σ)` for any `L²` contraction `0 ≤ Γ_F ≤ 1`.
3. **Concrete momentum-space Fermi sea `1(‖p‖² < κ)` on `HubbardPlane.momMeasure`**:
   Proves from scratch the Fermi-sea sum rule `τ_F - κ ρ_F + a_κ = 0`, vanishing current
   `∫_{‖p‖² < κ} p_a dp/(2π)^d = 0`, exact modulated plane-wave density and kinetic energy
   identities `ρ_F |∇f|² + τ_F |f|²` without mixed terms, concrete Equation (3.2),
   `seaDensityMom d m = fermiDensity d m`, and the `HubbardFerro` constants identity
   `tauStarConst d - kappaConst d * rhoStarConst d + a = 0`.
-/

section AbstractSeaReduction

/-- Abstract Fermi-sea reduction for Lemma 3.1 (Equation 3.2): combining any zero-current
local sea functional `(ρ_F, τ_F)` satisfying `τ_F - κ * ρ_F + a ≤ 0` with the partition-of-unity
gradient inequality from `SpinFramePartition`. -/
theorem abstract_slowSea_excess_le {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} (hψ_supp : tsupport ψ ⊆ P.D)
    {ρ_F τ_F κ a : ℝ} (hρ_nn : 0 ≤ ρ_F) (hsum_rule : τ_F - κ * ρ_F + a ≤ 0)
    (x : Space d) {ρ_x t_x : ℝ}
    (hρ : ρ_x = ρ_F * ∑' k : ι, ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2)
    (ht : t_x ≤ ∑' k : ι,
      (ρ_F * gradSq (modulatedSpinor P.D P.n P.θ ψ k) x +
        τ_F * ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2))
    (hdn : x ∈ tsupport ψ → DifferentiableAt ℝ P.n x)
    (hdψ : x ∈ tsupport ψ → DifferentiableAt ℝ ψ x)
    (hdθ : x ∈ tsupport ψ → ∀ k : ι, DifferentiableAt ℝ (P.θ k) x) :
    ρ_x = ρ_F * (ψ x) ^ 2 ∧
    t_x - κ * ρ_x + a * (ψ x) ^ 2 ≤
      ρ_F * (gradSq ψ x + (1 / 3 : ℝ) * (ψ x) ^ 2 * gradSq P.n x +
        (ψ x) ^ 2 * ∑' k : ι, gradSq (P.θ k) x) := by
  have hsupp_sub : Function.support ψ ⊆ P.D := subset_closure.trans hψ_supp
  have hnorm_sum : ∑' k : ι, ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2 = (ψ x) ^ 2 :=
    tsum_modulatedSpinor_norm_sq P hsupp_sub x
  have hρ_eq : ρ_x = ρ_F * (ψ x) ^ 2 := by rw [hρ, hnorm_sum]
  refine ⟨hρ_eq, ?_⟩
  have hsplit :
      ∑' k : ι,
        (ρ_F * gradSq (modulatedSpinor P.D P.n P.θ ψ k) x +
          τ_F * ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2) =
      ρ_F * (∑' k : ι, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x) +
        τ_F * (ψ x) ^ 2 := by
    by_cases hx_ts : x ∈ tsupport ψ
    · have hxD : x ∈ P.D := hψ_supp hx_ts
      obtain ⟨V, hV, hfin⟩ := P.locallyFinite_θ x hxD
      obtain ⟨W, hWV, hW_open, hxW⟩ := mem_nhds_iff.mp hV
      let U := W ∩ P.D
      have hU_open : IsOpen U := hW_open.inter P.isOpen_D
      have hU_fin : {k : ι | (U ∩ Function.support (P.θ k)).Nonempty}.Finite :=
        hfin.subset (fun k hk => hk.mono (inter_subset_inter_left _ (inter_subset_left.trans hWV)))
      let s := hU_fin.toFinset
      have hout : ∀ k : ι, k ∉ s →
          modulatedSpinor P.D P.n P.θ ψ k x = 0 ∧
          gradSq (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
        intro k hk
        have hnot_ts : x ∉ tsupport (P.θ k) := by
          intro hts
          apply hk
          rw [Set.Finite.mem_toFinset]
          rw [tsupport, mem_closure_iff] at hts
          obtain ⟨z, hzU, hzf⟩ := hts U hU_open ⟨hxW, hxD⟩
          exact ⟨z, hzU, hzf⟩
        have hnhds : (tsupport (P.θ k))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hnot_ts
        have hev : modulatedSpinor P.D P.n P.θ ψ k =ᶠ[𝓝 x] (0 : Space d → Spinor) := by
          filter_upwards [hnhds] with z hz
          have hz0 : P.θ k z = 0 := by
            by_contra hne
            exact hz (subset_closure hne)
          simp [modulatedSpinor, hz0]
        exact ⟨hev.eq_of_nhds, by rw [gradSq_eq_of_eventuallyEq hev, gradSq_zero]⟩
      have hts1 :
          (∑' k : ι,
            (ρ_F * gradSq (modulatedSpinor P.D P.n P.θ ψ k) x +
              τ_F * ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2)) =
          ∑ k ∈ s,
            (ρ_F * gradSq (modulatedSpinor P.D P.n P.θ ψ k) x +
              τ_F * ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2) :=
        tsum_eq_sum (fun k hk => by simp [(hout k hk).1, (hout k hk).2])
      have hts2 :
          (∑' k : ι, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x) =
            ∑ k ∈ s, gradSq (modulatedSpinor P.D P.n P.θ ψ k) x :=
        tsum_eq_sum (fun k hk => (hout k hk).2)
      have hts3 :
          (∑' k : ι, ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2) =
            ∑ k ∈ s, ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2 :=
        tsum_eq_sum (fun k hk => by simp [(hout k hk).1])
      rw [hts1, hts2, ← hnorm_sum, hts3, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
    · have hψ0 : ψ x = 0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hx_ts).1
      have hfk0 : ∀ k : ι,
          modulatedSpinor P.D P.n P.θ ψ k x = 0 ∧
          gradSq (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
        intro k
        have hnot_fk : x ∉ tsupport (modulatedSpinor P.D P.n P.θ ψ k) := by
          intro hmem
          apply hx_ts
          refine closure_mono (fun z hz => ?_) hmem
          intro hψz
          apply hz
          simp [modulatedSpinor, hψz]
        exact eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hnot_fk
      simp [hψ0, (hfk0 _).1, (hfk0 _).2]
  have hkin := tsum_gradSq_modulatedSpinor_le P hψ_supp x hdn hdψ hdθ
  have hchem : (τ_F - κ * ρ_F + a) * (ψ x) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hsum_rule (sq_nonneg (ψ x))
  have hchem' : τ_F * (ψ x) ^ 2 - κ * ρ_x + a * (ψ x) ^ 2 ≤ 0 := by
    rw [hρ_eq]
    have hexpand :
        (τ_F - κ * ρ_F + a) * (ψ x) ^ 2 =
          τ_F * (ψ x) ^ 2 - κ * (ρ_F * (ψ x) ^ 2) + a * (ψ x) ^ 2 := by
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hkin hρ_nn
  linarith [ht, hsplit, hchem', hmul]

end AbstractSeaReduction

section L2OperatorDomination

/-- Integrated `L²` quadratic-form identity for `0 ≤ Γ' ≤ (1/2) 1_D (1 + n · σ)`:
integrating the patchwise projections against any spinor field `h : Space d → Spinor` gives
`∫ x, ∑_k θ_k(x)² |⟪χ_k(x), h(x)⟫|² = ∫ x in D, Re ⟪h(x), P_{n(x)} h(x)⟫`. -/
theorem integral_tsum_partitionSpinor_quadForm {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) (h : Space d → Spinor) :
    (∫ x : Space d,
      ∑' k : ι, (P.θ k x) ^ 2 * ‖⟪partitionSpinor P.D P.n P.θ k x, h x⟫_ℂ‖ ^ 2) =
      ∫ x in P.D, (⟪h x, pauliProject (P.n x) (h x)⟫_ℂ).re := by
  have hpt :
      (fun x : Space d =>
        ∑' k : ι, (P.θ k x) ^ 2 * ‖⟪partitionSpinor P.D P.n P.θ k x, h x⟫_ℂ‖ ^ 2) =
      P.D.indicator (fun x => ‖pauliProject (P.n x) (h x)‖ ^ 2) := by
    ext x
    exact tsum_partitionSpinor_quadForm P x (h x)
  rw [hpt, integral_indicator P.isOpen_D.measurableSet]
  refine setIntegral_congr_fun P.isOpen_D.measurableSet (fun x hx => ?_)
  rw [pauliProject_inner_self (P.norm_n x hx) (h x), Complex.ofReal_re]

end L2OperatorDomination

section MomentumFermiSea

/-- The Fermi ball `{p : Mom d.toNat | ‖p‖² < κ}` in momentum space. -/
def fermiBall (d : Dim) (κ : ℝ) : Set (HubbardTexture.Mom d.toNat) :=
  {p | ‖p‖ ^ 2 < κ}

/-- Particle density `ρ_F(κ) = ∫_{‖p‖² < κ} dp / (2π)^d` of the spinless free Fermi sea. -/
def seaDensityMom (d : Dim) (κ : ℝ) : ℝ :=
  (HubbardPlane.momMeasure d.toNat (fermiBall d κ)).toReal

/-- Kinetic energy density `τ_F(κ) = ∫_{‖p‖² < κ} ‖p‖² dp / (2π)^d` of the spinless free Fermi sea. -/
def seaKineticMom (d : Dim) (κ : ℝ) : ℝ :=
  ∫ p in fermiBall d κ, ‖p‖ ^ 2 ∂(HubbardPlane.momMeasure d.toNat)

/-- Pressure / negative grand-canonical density `a_F(κ) = ∫ (κ - ‖p‖²)_+ dp / (2π)^d`. -/
def seaExcessMom (d : Dim) (κ : ℝ) : ℝ :=
  ∫ p : HubbardTexture.Mom d.toNat, max (κ - ‖p‖ ^ 2) 0 ∂(HubbardPlane.momMeasure d.toNat)

lemma measurableSet_fermiBall (d : Dim) (κ : ℝ) : MeasurableSet (fermiBall d κ) :=
  (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet

lemma fermiBall_subset_closedBall (d : Dim) (κ : ℝ) :
    fermiBall d κ ⊆ Metric.closedBall (0 : HubbardTexture.Mom d.toNat) (max κ 0 + 1) := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖p‖ ^ 2 < κ at hp
  nlinarith [sq_nonneg (‖p‖ - 1), norm_nonneg p, le_max_left κ 0, le_max_right κ 0]

lemma momMeasure_fermiBall_lt_top (d : Dim) (κ : ℝ) :
    HubbardPlane.momMeasure d.toNat (fermiBall d κ) < ⊤ := by
  unfold HubbardPlane.momMeasure
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono (fermiBall_subset_closedBall d κ)).trans_lt measure_closedBall_lt_top)

lemma integrableOn_fermiBall_of_continuous {d : Dim} (κ : ℝ)
    {φ : HubbardTexture.Mom d.toNat → ℝ} (hφ : Continuous φ) :
    IntegrableOn φ (fermiBall d κ) (HubbardPlane.momMeasure d.toNat) := by
  have hcpt : IsCompact (Metric.closedBall (0 : HubbardTexture.Mom d.toNat) (max κ 0 + 1)) :=
    isCompact_closedBall _ _
  have hint_vol : IntegrableOn φ (Metric.closedBall 0 (max κ 0 + 1)) volume :=
    hφ.continuousOn.integrableOn_compact hcpt
  have hint_sub : IntegrableOn φ (fermiBall d κ) volume :=
    hint_vol.mono_set (fermiBall_subset_closedBall d κ)
  unfold IntegrableOn HubbardPlane.momMeasure
  rw [Measure.restrict_smul]
  exact hint_sub.smul_measure ENNReal.ofReal_ne_top

lemma seaDensityMom_nonneg (d : Dim) (κ : ℝ) : 0 ≤ seaDensityMom d κ :=
  ENNReal.toReal_nonneg

lemma seaKineticMom_nonneg (d : Dim) (κ : ℝ) : 0 ≤ seaKineticMom d κ :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- Exact Fermi-sea sum rule `τ_F(κ) - κ ρ_F(κ) + a_F(κ) = 0`. -/
theorem seaKineticMom_sub_mul_add_excess (d : Dim) (κ : ℝ) :
    seaKineticMom d κ - κ * seaDensityMom d κ + seaExcessMom d κ = 0 := by
  have hpt :
      (fun p : HubbardTexture.Mom d.toNat => max (κ - ‖p‖ ^ 2) 0) =
        (fermiBall d κ).indicator (fun p => κ - ‖p‖ ^ 2) := by
    ext p
    by_cases hp : p ∈ fermiBall d κ
    · have hlt : ‖p‖ ^ 2 < κ := hp
      rw [Set.indicator_of_mem hp, max_eq_left (by linarith)]
    · have hge : κ ≤ ‖p‖ ^ 2 := not_lt.mp hp
      rw [Set.indicator_of_notMem hp, max_eq_right (by linarith)]
  have hint_const : IntegrableOn (fun _ : HubbardTexture.Mom d.toNat => κ) (fermiBall d κ)
      (HubbardPlane.momMeasure d.toNat) :=
    integrableOn_fermiBall_of_continuous κ continuous_const
  have hint_sq : IntegrableOn (fun p : HubbardTexture.Mom d.toNat => ‖p‖ ^ 2) (fermiBall d κ)
      (HubbardPlane.momMeasure d.toNat) :=
    integrableOn_fermiBall_of_continuous κ (continuous_norm.pow 2)
  have hex : seaExcessMom d κ = κ * seaDensityMom d κ - seaKineticMom d κ := by
    unfold seaExcessMom
    rw [hpt, integral_indicator (measurableSet_fermiBall d κ),
      integral_sub hint_const hint_sq, setIntegral_const, smul_eq_mul]
    unfold seaDensityMom seaKineticMom Measure.real
    ring
  linarith

/-- Zero current of the free Fermi sea: `∫_{‖p‖² < κ} p_a dp / (2π)^d = 0`. -/
theorem seaCurrentMom_eq_zero (d : Dim) (κ : ℝ) (a : Fin d.toNat) :
    ∫ p in fermiBall d κ, p a ∂(HubbardPlane.momMeasure d.toNat) = 0 := by
  let g : HubbardTexture.Mom d.toNat → ℝ := (fermiBall d κ).indicator (fun p => p a)
  have hodd : ∀ p : HubbardTexture.Mom d.toNat, g (-p) = -g p := by
    intro p
    have hmem : (-p ∈ fermiBall d κ) ↔ (p ∈ fermiBall d κ) := by
      simp [fermiBall]
    by_cases hp : p ∈ fermiBall d κ
    · have hnp : -p ∈ fermiBall d κ := hmem.mpr hp
      simp [g, hp, hnp]
    · have hnp : -p ∉ fermiBall d κ := fun h => hp (hmem.mp h)
      simp [g, hp, hnp]
  have hvol_zero : ∫ p : HubbardTexture.Mom d.toNat, g p ∂volume = 0 := by
    have hneg : ∫ p, g (-p) ∂volume = ∫ p, g p ∂volume := integral_neg_eq_self g volume
    have hneg' : ∫ p, g (-p) ∂volume = -(∫ p, g p ∂volume) := by
      simp_rw [hodd]
      exact integral_neg g
    linarith
  rw [← integral_indicator (measurableSet_fermiBall d κ)]
  change ∫ p, g p ∂(HubbardPlane.momMeasure d.toNat) = 0
  unfold HubbardPlane.momMeasure
  rw [integral_smul_measure, hvol_zero, smul_zero]

/-- Spinor-valued modulated plane wave `e^{i p · x} • f(x)`. -/
def seaWave {d : Dim} (f : Space d → Spinor) (p : HubbardTexture.Mom d.toNat)
    (x : Space d) : Spinor :=
  Complex.exp (Complex.I * ((inner ℝ p x : ℝ) : ℂ)) • f x

lemma norm_seaWave {d : Dim} (f : Space d → Spinor) (p : HubbardTexture.Mom d.toNat)
    (x : Space d) :
    ‖seaWave f p x‖ = ‖f x‖ := by
  rw [seaWave, norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Modulated Fermi-sea particle density `∫_{‖p‖² < κ} ‖e^{i p·x} f(x)‖² dp/(2π)^d = ρ_F(κ) ‖f(x)‖²`. -/
theorem integral_norm_seaWave_sq {d : Dim} (κ : ℝ) (f : Space d → Spinor) (x : Space d) :
    (∫ p in fermiBall d κ, ‖seaWave f p x‖ ^ 2 ∂(HubbardPlane.momMeasure d.toNat)) =
      seaDensityMom d κ * ‖f x‖ ^ 2 := by
  simp_rw [norm_seaWave]
  rw [setIntegral_const, smul_eq_mul]
  rfl

private lemma continuous_mom_apply {d : Dim} (a : Fin d.toNat) :
    Continuous (fun p : HubbardTexture.Mom d.toNat => p a) :=
  contDiff_piLp_apply (𝕜 := ℝ) (n := (1 : WithTop ℕ∞)) 2 |>.continuous

private lemma inner_axis_right {d : Dim} (p : HubbardTexture.Mom d.toNat) (a : Fin d.toNat) :
    inner ℝ p (HubbardRegion.axis (d := d) a) = p a := by
  unfold HubbardRegion.axis
  rw [real_inner_comm, EuclideanSpace.inner_single_left]
  simp

private lemma fderiv_seaWave_axis_eq {d : Dim} {f : Space d → Spinor} {x : Space d}
    (hdf : DifferentiableAt ℝ f x) (p : HubbardTexture.Mom d.toNat) (a : Fin d.toNat) :
    fderiv ℝ (seaWave f p) x (HubbardRegion.axis (d := d) a) =
      Complex.exp (((inner ℝ p x : ℝ) : ℂ) * Complex.I) •
        (fderiv ℝ f x (HubbardRegion.axis (d := d) a) +
          (((p a : ℝ) : ℂ) * Complex.I) • f x) := by
  let v := HubbardRegion.axis (d := d) a
  let hline : ℝ → Space d := fun t => x + t • v
  let E : Space d → ℂ := fun z => Complex.exp (((inner ℝ p z : ℝ) : ℂ) * Complex.I)
  have hwave_eq : seaWave f p = fun z => E z • f z := by
    ext z i
    simp [seaWave, E, mul_comm Complex.I]
  have hE_c1 : ContDiff ℝ 1 E :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.inner ℝ contDiff_id)).mul
      contDiff_const).cexp
  have hd_wave : DifferentiableAt ℝ (fun z => E z • f z) x :=
    ((hE_c1.differentiable one_ne_zero).differentiableAt).smul hdf
  have hd_wave_l :
      HasDerivAt (fun t : ℝ => E (hline t) • f (hline t))
        (fderiv ℝ (fun z => E z • f z) x v) 0 :=
    hd_wave.hasFDerivAt.hasLineDerivAt v
  have hdf_l : HasDerivAt (fun t : ℝ => f (hline t)) (fderiv ℝ f x v) 0 :=
    hdf.hasFDerivAt.hasLineDerivAt v
  have hin_l : HasDerivAt (fun t : ℝ => inner ℝ p (hline t)) (p a) 0 := by
    have hfun : (fun t : ℝ => inner ℝ p (hline t)) = fun t => inner ℝ p x + t * p a := by
      ext t
      simp only [hline, v, inner_add_right, real_inner_smul_right, inner_axis_right]
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p a)).const_add (inner ℝ p x)
  have hE_l :
      HasDerivAt (fun t : ℝ => E (hline t)) (E x * (((p a : ℝ) : ℂ) * Complex.I)) 0 := by
    have h1 :
        HasDerivAt (fun t : ℝ => ((inner ℝ p (hline t) : ℝ) : ℂ) * Complex.I)
          (((p a : ℝ) : ℂ) * Complex.I) 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hin_l).mul_const Complex.I
    simpa [E, hline] using h1.cexp
  rw [hwave_eq]
  have hu := hd_wave_l.unique (hE_l.smul hdf_l)
  have h0 : hline 0 = x := by simp [hline]
  rw [hu, h0, smul_add, smul_smul]

private lemma norm_fderiv_seaWave_axis_sq {d : Dim} {f : Space d → Spinor} {x : Space d}
    (hdf : DifferentiableAt ℝ f x) (p : HubbardTexture.Mom d.toNat) (a : Fin d.toNat) :
    ‖fderiv ℝ (seaWave f p) x (HubbardRegion.axis (d := d) a)‖ ^ 2 =
      ‖fderiv ℝ f x (HubbardRegion.axis (d := d) a)‖ ^ 2 +
        (p a) ^ 2 * ‖f x‖ ^ 2 +
        2 * (⟪fderiv ℝ f x (HubbardRegion.axis (d := d) a), Complex.I • f x⟫_ℂ).re * p a := by
  rw [fderiv_seaWave_axis_eq hdf p a, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set df := fderiv ℝ f x (HubbardRegion.axis (d := d) a)
  set w := (((p a : ℝ) : ℂ) * Complex.I) • f x
  have hadd : df + w = df - (-w) := by rw [sub_neg_eq_add]
  rw [hadd, spinor_norm_sub_sq]
  have hw_norm : ‖-w‖ ^ 2 = (p a) ^ 2 * ‖f x‖ ^ 2 := by
    dsimp only [w]
    rw [norm_neg, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hw_inner : (⟪df, -w⟫_ℂ).re = -((⟪df, Complex.I • f x⟫_ℂ).re * p a) := by
    dsimp only [w]
    rw [inner_neg_right, Complex.neg_re, ← smul_smul, inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hw_norm, hw_inner]
  ring

/-- Exact isotropic kinetic energy density of a Fermi-sea modulated spinor `f`:
`∫_{‖p‖² < κ} |∇(e^{i p·x} f(x))|² dp/(2π)^d = ρ_F(κ) |∇f(x)|² + τ_F(κ) ‖f(x)‖²`,
with no mixed term because the Fermi-sea current vanishes. -/
theorem integral_gradSq_seaWave {d : Dim} (κ : ℝ) {f : Space d → Spinor} {x : Space d}
    (hdf : DifferentiableAt ℝ f x) :
    (∫ p in fermiBall d κ, gradSq (seaWave f p) x ∂(HubbardPlane.momMeasure d.toNat)) =
      seaDensityMom d κ * gradSq f x + seaKineticMom d κ * ‖f x‖ ^ 2 := by
  let c : Fin d.toNat → ℝ :=
    fun a => 2 * (⟪fderiv ℝ f x (HubbardRegion.axis (d := d) a), Complex.I • f x⟫_ℂ).re
  have hpt : ∀ p : HubbardTexture.Mom d.toNat,
      gradSq (seaWave f p) x =
        (gradSq f x + ‖p‖ ^ 2 * ‖f x‖ ^ 2) + ∑ a : Fin d.toNat, c a * p a := by
    intro p
    unfold gradSq
    simp_rw [norm_fderiv_seaWave_axis_sq hdf p, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hp_sq : ∑ a : Fin d.toNat, (p a) ^ 2 = ‖p‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq]
    rw [hp_sq]
  simp_rw [hpt]
  have hint_const : IntegrableOn (fun _ : HubbardTexture.Mom d.toNat => gradSq f x)
      (fermiBall d κ) (HubbardPlane.momMeasure d.toNat) :=
    integrableOn_fermiBall_of_continuous κ continuous_const
  have hint_kin : IntegrableOn (fun p : HubbardTexture.Mom d.toNat => ‖p‖ ^ 2 * ‖f x‖ ^ 2)
      (fermiBall d κ) (HubbardPlane.momMeasure d.toNat) :=
    integrableOn_fermiBall_of_continuous κ ((continuous_norm.pow 2).mul continuous_const)
  have hint_curr : IntegrableOn (fun p : HubbardTexture.Mom d.toNat => ∑ a, c a * p a)
      (fermiBall d κ) (HubbardPlane.momMeasure d.toNat) :=
    integrableOn_fermiBall_of_continuous κ
      (continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_mom_apply a)))
  have hsplit1 :
      (∫ p in fermiBall d κ,
        ((gradSq f x + ‖p‖ ^ 2 * ‖f x‖ ^ 2) + ∑ a, c a * p a)
        ∂(HubbardPlane.momMeasure d.toNat)) =
      (∫ p in fermiBall d κ, (gradSq f x + ‖p‖ ^ 2 * ‖f x‖ ^ 2)
        ∂(HubbardPlane.momMeasure d.toNat)) +
      (∫ p in fermiBall d κ, (∑ a, c a * p a) ∂(HubbardPlane.momMeasure d.toNat)) :=
    integral_add (hint_const.add hint_kin) hint_curr
  have hsplit2 :
      (∫ p in fermiBall d κ, (gradSq f x + ‖p‖ ^ 2 * ‖f x‖ ^ 2)
        ∂(HubbardPlane.momMeasure d.toNat)) =
      (∫ _ in fermiBall d κ, gradSq f x ∂(HubbardPlane.momMeasure d.toNat)) +
      (∫ p in fermiBall d κ, ‖p‖ ^ 2 * ‖f x‖ ^ 2 ∂(HubbardPlane.momMeasure d.toNat)) :=
    integral_add hint_const hint_kin
  rw [hsplit1, hsplit2]
  have h1 :
      (∫ _ in fermiBall d κ, gradSq f x ∂(HubbardPlane.momMeasure d.toNat)) =
        seaDensityMom d κ * gradSq f x := by
    rw [setIntegral_const, smul_eq_mul]
    rfl
  have h2 :
      (∫ p in fermiBall d κ, ‖p‖ ^ 2 * ‖f x‖ ^ 2 ∂(HubbardPlane.momMeasure d.toNat)) =
        seaKineticMom d κ * ‖f x‖ ^ 2 := by
    rw [integral_mul_const]
    rfl
  have h3 :
      (∫ p in fermiBall d κ, (∑ a, c a * p a) ∂(HubbardPlane.momMeasure d.toNat)) = 0 := by
    have hsum_eq := integral_finsetSum (μ := (HubbardPlane.momMeasure d.toNat).restrict (fermiBall d κ))
      Finset.univ (f := fun a (p : HubbardTexture.Mom d.toNat) => c a * p a)
      (fun a _ => integrableOn_fermiBall_of_continuous κ ((continuous_mom_apply a).const_mul (c a)))
    rw [hsum_eq]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [integral_const_mul, seaCurrentMom_eq_zero d κ a, mul_zero]
  rw [h1, h2, h3, add_zero]

/-- Anisotropic Pauli kinetic energy bound for a Fermi-sea modulated spinor `f`:
`∫_{‖p‖² < κ} pauliKineticDensity d n_x (seaWave f p) x dp/(2π)^d ≤ ρ_F(κ) |∇f(x)|² + τ_F(κ) ‖f(x)‖²`. -/
theorem integral_pauliKineticDensity_seaWave_le {d : Dim} (κ : ℝ)
    {n_x : Direction} (hn : ‖n_x‖ = 1) (f : Space d → Spinor) (x : Space d) :
    (∫ p in fermiBall d κ,
      pauliKineticDensity d n_x (seaWave f p) x ∂(HubbardPlane.momMeasure d.toNat)) ≤
      seaDensityMom d κ * gradSq f x + seaKineticMom d κ * ‖f x‖ ^ 2 := by
  by_cases hdf : DifferentiableAt ℝ f x
  · rw [← integral_gradSq_seaWave κ hdf]
    have hint_rhs : IntegrableOn (fun p => gradSq (seaWave f p) x)
        (fermiBall d κ) (HubbardPlane.momMeasure d.toNat) := by
      have hcont : Continuous (fun p : HubbardTexture.Mom d.toNat => gradSq (seaWave f p) x) := by
        unfold gradSq
        have hfn :
            (fun p : HubbardTexture.Mom d.toNat =>
              ∑ a : Fin d.toNat,
                ‖fderiv ℝ (seaWave f p) x (HubbardRegion.axis (d := d) a)‖ ^ 2) =
            fun p =>
              ∑ a : Fin d.toNat,
                (‖fderiv ℝ f x (HubbardRegion.axis (d := d) a)‖ ^ 2 +
                  (p a) ^ 2 * ‖f x‖ ^ 2 +
                  2 * (⟪fderiv ℝ f x (HubbardRegion.axis (d := d) a),
                    Complex.I • f x⟫_ℂ).re * p a) := by
          ext p
          exact Finset.sum_congr rfl (fun a _ => norm_fderiv_seaWave_axis_sq hdf p a)
        rw [hfn]
        refine continuous_finsetSum _ (fun a _ => ?_)
        exact (continuous_const.add (((continuous_mom_apply a).pow 2).mul continuous_const)).add
          (continuous_const.mul (continuous_mom_apply a))
      exact integrableOn_fermiBall_of_continuous κ hcont
    have hint_lhs : IntegrableOn (fun p => pauliKineticDensity d n_x (seaWave f p) x)
        (fermiBall d κ) (HubbardPlane.momMeasure d.toNat) := by
      have hterm_cont : Continuous (fun q : Spinor => pauliTerm d n_x q) := by
        unfold pauliTerm
        have hp : Continuous (fun q : Spinor => pauliProject n_x q) :=
          (contDiff_pauliProject_right (k := 1) n_x).continuous
        exact (hp.norm.pow 2).add (continuous_const.mul ((continuous_id.sub hp).norm.pow 2))
      have hfd_cont : ∀ a : Fin d.toNat,
          Continuous (fun p : HubbardTexture.Mom d.toNat =>
            fderiv ℝ (seaWave f p) x (HubbardRegion.axis (d := d) a)) := by
        intro a
        have hfeq :
            (fun p : HubbardTexture.Mom d.toNat =>
              fderiv ℝ (seaWave f p) x (HubbardRegion.axis (d := d) a)) =
            fun p =>
              Complex.exp (((inner ℝ p x : ℝ) : ℂ) * Complex.I) •
                (fderiv ℝ f x (HubbardRegion.axis (d := d) a) +
                  (((p a : ℝ) : ℂ) * Complex.I) • f x) := by
          ext p i
          rw [fderiv_seaWave_axis_eq hdf p a]
        rw [hfeq]
        have hc1 : Continuous (fun p : HubbardTexture.Mom d.toNat =>
            Complex.exp (((inner ℝ p x : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
              continuous_const)
        have hc2 : Continuous (fun p : HubbardTexture.Mom d.toNat =>
            fderiv ℝ f x (HubbardRegion.axis (d := d) a) +
              (((p a : ℝ) : ℂ) * Complex.I) • f x) :=
          continuous_const.add
            (((Complex.continuous_ofReal.comp (continuous_mom_apply a)).mul continuous_const).smul
              continuous_const)
        exact hc1.smul hc2
      exact integrableOn_fermiBall_of_continuous κ
        (continuous_finsetSum _ (fun a _ => hterm_cont.comp (hfd_cont a)))
    exact integral_mono hint_lhs hint_rhs (fun p => pauliKineticDensity_le_gradSq d hn _ x)
  · have hwave_nd : ∀ p : HubbardTexture.Mom d.toNat, ¬ DifferentiableAt ℝ (seaWave f p) x := by
      intro p hdw
      apply hdf
      have hinv_c1 : ContDiff ℝ 1
          (fun z : Space d => Complex.exp (-Complex.I * ((inner ℝ p z : ℝ) : ℂ))) :=
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.inner ℝ contDiff_id))).cexp
      have hfeq : f = fun z =>
          Complex.exp (-Complex.I * ((inner ℝ p z : ℝ) : ℂ)) • seaWave f p z := by
        ext z i
        simp only [seaWave, smul_smul, ← Complex.exp_add]
        have hexp :
            -Complex.I * ((inner ℝ p z : ℝ) : ℂ) + Complex.I * ((inner ℝ p z : ℝ) : ℂ) = 0 := by
          ring
        rw [hexp, Complex.exp_zero, one_smul]
      rw [hfeq]
      exact ((hinv_c1.differentiable one_ne_zero).differentiableAt).smul hdw
    have hlhs :
        (∫ p in fermiBall d κ,
          pauliKineticDensity d n_x (seaWave f p) x ∂(HubbardPlane.momMeasure d.toNat)) = 0 := by
      have h0 : ∀ p, pauliKineticDensity d n_x (seaWave f p) x = 0 := by
        intro p
        simp [pauliKineticDensity, pauliTerm, pauliProject_zero_right,
          fderiv_zero_of_not_differentiableAt (hwave_nd p)]
      simp [h0]
    rw [hlhs]
    have hgrad0 : gradSq f x = 0 := by
      simp [gradSq, fderiv_zero_of_not_differentiableAt hdf]
    rw [hgrad0, mul_zero, zero_add]
    exact mul_nonneg (seaKineticMom_nonneg d κ) (sq_nonneg _)

/-- Concrete momentum-space realization of Lemma 3.1 (Equation 3.2):
the localized spin-textured Fermi sea `∑_k (ψ θ_k χ_k) Γ_F (ψ θ_k χ_k)*` has particle density
`ρ(x) = ρ_F(κ) ψ(x)²` and local excess energy density bounded by
`ρ_F(κ) (|∇ψ(x)|² + (1/3) ψ(x)² |∇n(x)|² + ψ(x)² ∑_k |∇θ_k(x)|²)`. -/
theorem slowSea_excess_density_le {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} (hψ_supp : tsupport ψ ⊆ P.D)
    (κ : ℝ) (x : Space d)
    (hdn : x ∈ tsupport ψ → DifferentiableAt ℝ P.n x)
    (hdψ : x ∈ tsupport ψ → DifferentiableAt ℝ ψ x)
    (hdθ : x ∈ tsupport ψ → ∀ k : ι, DifferentiableAt ℝ (P.θ k) x) :
    let fk := fun k => modulatedSpinor P.D P.n P.θ ψ k
    let ρ_x := ∑' k : ι,
      ∫ p in fermiBall d κ, ‖seaWave (fk k) p x‖ ^ 2 ∂(HubbardPlane.momMeasure d.toNat)
    let t_x := ∑' k : ι,
      ∫ p in fermiBall d κ,
        pauliKineticDensity d (P.n x) (seaWave (fk k) p) x ∂(HubbardPlane.momMeasure d.toNat)
    ρ_x = seaDensityMom d κ * (ψ x) ^ 2 ∧
    t_x - κ * ρ_x + seaExcessMom d κ * (ψ x) ^ 2 ≤
      seaDensityMom d κ * (gradSq ψ x + (1 / 3 : ℝ) * (ψ x) ^ 2 * gradSq P.n x +
        (ψ x) ^ 2 * ∑' k : ι, gradSq (P.θ k) x) := by
  dsimp only
  have hρ_eq :
      (∑' k : ι,
        ∫ p in fermiBall d κ,
          ‖seaWave (modulatedSpinor P.D P.n P.θ ψ k) p x‖ ^ 2
          ∂(HubbardPlane.momMeasure d.toNat)) =
      seaDensityMom d κ * ∑' k : ι, ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2 := by
    simp_rw [integral_norm_seaWave_sq]
    exact tsum_mul_left
  have ht_le :
      (∑' k : ι,
        ∫ p in fermiBall d κ,
          pauliKineticDensity d (P.n x) (seaWave (modulatedSpinor P.D P.n P.θ ψ k) p) x
          ∂(HubbardPlane.momMeasure d.toNat)) ≤
      ∑' k : ι,
        (seaDensityMom d κ * gradSq (modulatedSpinor P.D P.n P.θ ψ k) x +
          seaKineticMom d κ * ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2) := by
    by_cases hx_ts : x ∈ tsupport ψ
    · have hxD : x ∈ P.D := hψ_supp hx_ts
      obtain ⟨V, hV, hfin⟩ := P.locallyFinite_θ x hxD
      obtain ⟨W, hWV, hW_open, hxW⟩ := mem_nhds_iff.mp hV
      let U := W ∩ P.D
      have hU_open : IsOpen U := hW_open.inter P.isOpen_D
      have hU_fin : {k : ι | (U ∩ Function.support (P.θ k)).Nonempty}.Finite :=
        hfin.subset (fun k hk => hk.mono (inter_subset_inter_left _ (inter_subset_left.trans hWV)))
      let s := hU_fin.toFinset
      have hout : ∀ k : ι, k ∉ s →
          (∫ p in fermiBall d κ,
            pauliKineticDensity d (P.n x)
              (seaWave (modulatedSpinor P.D P.n P.θ ψ k) p) x
            ∂(HubbardPlane.momMeasure d.toNat)) = 0 ∧
          seaDensityMom d κ * gradSq (modulatedSpinor P.D P.n P.θ ψ k) x +
            seaKineticMom d κ * ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2 = 0 := by
        intro k hk
        have hnot_ts : x ∉ tsupport (P.θ k) := by
          intro hts
          apply hk
          rw [Set.Finite.mem_toFinset]
          rw [tsupport, mem_closure_iff] at hts
          obtain ⟨z, hzU, hzf⟩ := hts U hU_open ⟨hxW, hxD⟩
          exact ⟨z, hzU, hzf⟩
        have hnhds : (tsupport (P.θ k))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hnot_ts
        have hev : modulatedSpinor P.D P.n P.θ ψ k =ᶠ[𝓝 x] (0 : Space d → Spinor) := by
          filter_upwards [hnhds] with z hz
          have hz0 : P.θ k z = 0 := by
            by_contra hne
            exact hz (subset_closure hne)
          simp [modulatedSpinor, hz0]
        refine ⟨?_, ?_⟩
        · have hpk0 : ∀ p,
              pauliKineticDensity d (P.n x)
                (seaWave (modulatedSpinor P.D P.n P.θ ψ k) p) x = 0 := by
            intro p
            have hw_ev : seaWave (modulatedSpinor P.D P.n P.θ ψ k) p =ᶠ[𝓝 x]
                (0 : Space d → Spinor) := by
              filter_upwards [hev] with z hz
              simp [seaWave, hz]
            have hfd : fderiv ℝ (seaWave (modulatedSpinor P.D P.n P.θ ψ k) p) x = 0 := by
              rw [hw_ev.fderiv_eq]
              exact (hasFDerivAt_const (0 : Spinor) x).fderiv
            simp [pauliKineticDensity, pauliTerm, pauliProject_zero_right, hfd]
          simp [hpk0]
        · have hf0 : modulatedSpinor P.D P.n P.θ ψ k x = 0 := hev.eq_of_nhds
          have hg0 : gradSq (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
            rw [gradSq_eq_of_eventuallyEq hev, gradSq_zero]
          simp [hf0, hg0]
      have hts1 :
          (∑' k : ι,
            ∫ p in fermiBall d κ,
              pauliKineticDensity d (P.n x) (seaWave (modulatedSpinor P.D P.n P.θ ψ k) p) x
              ∂(HubbardPlane.momMeasure d.toNat)) =
          ∑ k ∈ s,
            ∫ p in fermiBall d κ,
              pauliKineticDensity d (P.n x) (seaWave (modulatedSpinor P.D P.n P.θ ψ k) p) x
              ∂(HubbardPlane.momMeasure d.toNat) :=
        tsum_eq_sum (fun k hk => (hout k hk).1)
      have hts2 :
          (∑' k : ι,
            (seaDensityMom d κ * gradSq (modulatedSpinor P.D P.n P.θ ψ k) x +
              seaKineticMom d κ * ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2)) =
          ∑ k ∈ s,
            (seaDensityMom d κ * gradSq (modulatedSpinor P.D P.n P.θ ψ k) x +
              seaKineticMom d κ * ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2) :=
        tsum_eq_sum (fun k hk => (hout k hk).2)
      rw [hts1, hts2]
      exact Finset.sum_le_sum (fun k _ =>
        integral_pauliKineticDensity_seaWave_le κ (P.norm_n x hxD) _ x)
    · have hfk_out : ∀ k : ι,
          (∫ p in fermiBall d κ,
            pauliKineticDensity d (P.n x)
              (seaWave (modulatedSpinor P.D P.n P.θ ψ k) p) x
            ∂(HubbardPlane.momMeasure d.toNat)) = 0 ∧
          seaDensityMom d κ * gradSq (modulatedSpinor P.D P.n P.θ ψ k) x +
            seaKineticMom d κ * ‖modulatedSpinor P.D P.n P.θ ψ k x‖ ^ 2 = 0 := by
        intro k
        have hnot_fk : x ∉ tsupport (modulatedSpinor P.D P.n P.θ ψ k) := by
          intro hmem
          apply hx_ts
          refine closure_mono (fun z hz => ?_) hmem
          intro hψz
          apply hz
          simp [modulatedSpinor, hψz]
        have hev : modulatedSpinor P.D P.n P.θ ψ k =ᶠ[𝓝 x] (0 : Space d → Spinor) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot_fk] with z hz
          by_contra hne
          exact hz (subset_closure hne)
        refine ⟨?_, ?_⟩
        · have hpk0 : ∀ p,
              pauliKineticDensity d (P.n x)
                (seaWave (modulatedSpinor P.D P.n P.θ ψ k) p) x = 0 := by
            intro p
            have hw_ev : seaWave (modulatedSpinor P.D P.n P.θ ψ k) p =ᶠ[𝓝 x]
                (0 : Space d → Spinor) := by
              filter_upwards [hev] with z hz
              simp [seaWave, hz]
            have hfd : fderiv ℝ (seaWave (modulatedSpinor P.D P.n P.θ ψ k) p) x = 0 := by
              rw [hw_ev.fderiv_eq]
              exact (hasFDerivAt_const (0 : Spinor) x).fderiv
            simp [pauliKineticDensity, pauliTerm, pauliProject_zero_right, hfd]
          simp [hpk0]
        · have hf0 : modulatedSpinor P.D P.n P.θ ψ k x = 0 := hev.eq_of_nhds
          have hg0 : gradSq (modulatedSpinor P.D P.n P.θ ψ k) x = 0 := by
            rw [gradSq_eq_of_eventuallyEq hev, gradSq_zero]
          simp [hf0, hg0]
      simp [(hfk_out _).1, (hfk_out _).2]
  exact abstract_slowSea_excess_le P hψ_supp (seaDensityMom_nonneg d κ)
    (seaKineticMom_sub_mul_add_excess d κ).le x hρ_eq ht_le hdn hdψ hdθ

end MomentumFermiSea

section HubbardFerroConstants

/-- Critical free-fermion kinetic energy density `τ_* = (d / (d + 2)) κ_d ρ_*` corresponding to
`HubbardFerro.kappaConst d` and `HubbardFerro.rhoStarConst d`. -/
def tauStarConst (d : Dim) : ℝ :=
  (d.toReal / (d.toReal + 2)) * kappaConst d * rhoStarConst d

lemma unitBallVol_pos (d : Dim) : 0 < unitBallVol d := by
  cases d <;> unfold unitBallVol <;> positivity

lemma fermiL1_pos (d : Dim) : 0 < fermiL1 d := by
  unfold fermiL1
  have hd : 0 < 1 + d.toReal / 2 := by cases d <;> unfold Dim.toReal <;> norm_num
  have hball : 0 < unitBallVol d := unitBallVol_pos d
  positivity

lemma unitBallVol_eq_gamma (d : Dim) :
    unitBallVol d = Real.sqrt Real.pi ^ d.toNat / Real.Gamma ((d.toNat : ℝ) / 2 + 1) := by
  cases d with
  | d2 =>
    unfold unitBallVol Dim.toNat
    have h2 : ((2 : ℕ) : ℝ) / 2 + 1 = 2 := by norm_num
    rw [h2, Real.Gamma_two, div_one, Real.sq_sqrt Real.pi_pos.le]
  | d3 =>
    unfold unitBallVol Dim.toNat
    have h3 : ((3 : ℕ) : ℝ) / 2 + 1 = (3 / 2 : ℝ) + 1 := by norm_num
    have h12 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h3, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    rw [h12, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    have hpow : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
    have hsne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hpow]
    field_simp [hsne]
    ring

/-- Agreement between the momentum-space integral `seaDensityMom d m` and the explicit formula
`HubbardFerro.fermiDensity d m` for `0 ≤ m`. -/
theorem seaDensityMom_eq_fermiDensity (d : Dim) {m : ℝ} (hm : 0 ≤ m) :
    seaDensityMom d m = fermiDensity d m := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · have hemp : fermiBall d 0 = ∅ := by
      ext p
      simp only [fermiBall, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact sq_nonneg ‖p‖
    have hd_ne : d.toReal / 2 ≠ 0 := by cases d <;> unfold Dim.toReal <;> norm_num
    simp [seaDensityMom, hemp, fermiDensity, Real.zero_rpow hd_ne]
  · have : Nonempty (Fin d.toNat) := ⟨⟨0, by cases d <;> decide⟩⟩
    have hball : fermiBall d m =
        Metric.ball (0 : HubbardTexture.Mom d.toNat) (Real.sqrt m) := by
      ext p
      simp only [fermiBall, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · intro h
        have h1 := Real.sqrt_lt_sqrt (sq_nonneg ‖p‖) h
        rwa [Real.sqrt_sq (norm_nonneg p)] at h1
      · intro h
        calc ‖p‖ ^ 2 < (Real.sqrt m) ^ 2 :=
              pow_lt_pow_left₀ h (norm_nonneg p) (by decide : 2 ≠ 0)
          _ = m := Real.sq_sqrt hm_pos.le
    unfold seaDensityMom HubbardPlane.momMeasure fermiDensity
    rw [hball, Measure.smul_apply, smul_eq_mul, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hsqrt_nn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
    have hpow_eq : (Real.sqrt m) ^ d.toNat = m ^ (d.toReal / 2) := by
      have hdn : (d.toNat : ℝ) = d.toReal := by cases d <;> rfl
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, hdn, ← Real.rpow_mul hm_pos.le]
      ring_nf
    have hgamma_pos : 0 < Real.Gamma ((d.toNat : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    rw [← ENNReal.ofReal_pow hsqrt_nn,
      ← ENNReal.ofReal_mul (pow_nonneg hsqrt_nn _),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg hsqrt_nn _)
          (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hgamma_pos.le))),
      ← unitBallVol_eq_gamma d, hpow_eq]
    ring

theorem seaDensityMom_kappaConst (d : Dim) (ha : 0 ≤ exchangeDensity d.toNat) :
    seaDensityMom d (kappaConst d) = rhoStarConst d := by
  have hκ_nn : 0 ≤ kappaConst d :=
    Real.rpow_nonneg (div_nonneg ha (fermiL1_pos d).le) _
  exact seaDensityMom_eq_fermiDensity d hκ_nn

/-- Agreement between the momentum-space integral `seaExcessMom d m` and
`fermiL1 d * m ^ (1 + d.toReal / 2)` for `0 ≤ m`, proved via Tonelli's theorem and FTC. -/
theorem seaExcessMom_eq_fermiL1 (d : Dim) {m : ℝ} (hm : 0 ≤ m) :
    seaExcessMom d m = fermiL1 d * m ^ (1 + d.toReal / 2) := by
  have hexp_pos : 0 < 1 + d.toReal / 2 := by
    cases d <;> unfold Dim.toReal <;> norm_num
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp [seaExcessMom, Real.zero_rpow hexp_pos.ne']
  · let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioo 0 m)
    let S : Set (HubbardTexture.Mom d.toNat × ℝ) := {q | ‖q.1‖ ^ 2 < q.2}
    have hS_meas : MeasurableSet S :=
      (isOpen_lt (continuous_fst.norm.pow 2) continuous_snd).measurableSet
    let F : HubbardTexture.Mom d.toNat → ℝ → ℝ≥0∞ :=
      fun p θ => S.indicator (1 : HubbardTexture.Mom d.toNat × ℝ → ℝ≥0∞) (p, θ)
    have hF_meas : Measurable (Function.uncurry F) := measurable_const.indicator hS_meas
    have hinner_θ : ∀ p : HubbardTexture.Mom d.toNat,
        (∫⁻ θ, F p θ ∂ν) = ENNReal.ofReal (max (m - ‖p‖ ^ 2) 0) := by
      intro p
      have hFp : F p = (Ioi (‖p‖ ^ 2)).indicator (1 : ℝ → ℝ≥0∞) := by
        ext θ
        by_cases hlt : ‖p‖ ^ 2 < θ
        · have hmem : (p, θ) ∈ S := hlt
          simp [F, hmem, hlt]
        · have hmem : (p, θ) ∉ S := hlt
          simp [F, hmem, hlt]
      have hinter : Ioi (‖p‖ ^ 2) ∩ Ioo 0 m = Ioo (‖p‖ ^ 2) m := by
        ext θ
        simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun h => ⟨h.1, h.2.2⟩,
          fun h => ⟨h.1, ⟨lt_of_le_of_lt (sq_nonneg _) h.1, h.2⟩⟩⟩
      rw [hFp, lintegral_indicator_one measurableSet_Ioi,
        Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioo]
      rcases le_total (m - ‖p‖ ^ 2) 0 with hle | hge
      · rw [max_eq_right hle, ENNReal.ofReal_eq_zero.mpr hle, ENNReal.ofReal_zero]
      · rw [max_eq_left hge]
    have hinner_p : ∀ θ : ℝ,
        (∫⁻ p : HubbardTexture.Mom d.toNat, F p θ ∂volume) = volume (fermiBall d θ) := by
      intro θ
      have hFθ : (fun p : HubbardTexture.Mom d.toNat => F p θ) =
          (fermiBall d θ).indicator (1 : HubbardTexture.Mom d.toNat → ℝ≥0∞) := by
        ext p
        by_cases hlt : ‖p‖ ^ 2 < θ
        · have h1 : (p, θ) ∈ S := hlt
          have h2 : p ∈ fermiBall d θ := hlt
          simp [F, h1, h2]
        · have h1 : (p, θ) ∉ S := hlt
          have h2 : p ∉ fermiBall d θ := hlt
          simp [F, h1, h2]
      rw [hFθ, lintegral_indicator_one (measurableSet_fermiBall d θ)]
    have hswap := lintegral_lintegral_swap (μ := (volume : Measure (HubbardTexture.Mom d.toNat)))
      (ν := ν) hF_meas.aemeasurable
    simp_rw [hinner_θ, hinner_p] at hswap
    let c_enn : ℝ≥0∞ := ENNReal.ofReal (((2 * Real.pi) ^ d.toNat)⁻¹)
    have hscaled :
        (∫⁻ p, ENNReal.ofReal (max (m - ‖p‖ ^ 2) 0) ∂(HubbardPlane.momMeasure d.toNat)) =
          ∫⁻ θ, ENNReal.ofReal (fermiDensity d θ) ∂ν := by
      unfold HubbardPlane.momMeasure
      rw [lintegral_smul_measure, smul_eq_mul, hswap,
        ← lintegral_const_mul' c_enn _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
      have hfin : HubbardPlane.momMeasure d.toNat (fermiBall d θ) ≠ ⊤ :=
        (momMeasure_fermiBall_lt_top d θ).ne
      have hmeas_eq :
          c_enn * volume (fermiBall d θ) = HubbardPlane.momMeasure d.toNat (fermiBall d θ) := by
        unfold HubbardPlane.momMeasure
        rw [Measure.smul_apply, smul_eq_mul]
      rw [hmeas_eq, ← seaDensityMom_eq_fermiDensity d hθ.1.le]
      unfold seaDensityMom
      exact (ENNReal.ofReal_toReal hfin).symm
    -- Evaluate LHS via integrability on `momMeasure`:
    have hint_lhs : Integrable (fun p : HubbardTexture.Mom d.toNat => max (m - ‖p‖ ^ 2) 0)
        (HubbardPlane.momMeasure d.toNat) := by
      have hcont : Continuous (fun p : HubbardTexture.Mom d.toNat => max (m - ‖p‖ ^ 2) 0) :=
        (continuous_const.sub (continuous_norm.pow 2)).max continuous_const
      have hcs : HasCompactSupport (fun p : HubbardTexture.Mom d.toNat => max (m - ‖p‖ ^ 2) 0) := by
        refine (isCompact_closedBall (0 : HubbardTexture.Mom d.toNat) (max m 0 + 1)).of_isClosed_subset
          isClosed_closure (closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall)
        have hpos : ‖p‖ ^ 2 < m := by
          by_contra hge
          exact hp (max_eq_right (by linarith [not_lt.mp hge]))
        exact fermiBall_subset_closedBall d m hpos
      exact (hcont.integrable_of_hasCompactSupport hcs).smul_measure ENNReal.ofReal_ne_top
    have hlhs_eq :
        ENNReal.ofReal (seaExcessMom d m) =
          ∫⁻ p, ENNReal.ofReal (max (m - ‖p‖ ^ 2) 0) ∂(HubbardPlane.momMeasure d.toNat) :=
      ofReal_integral_eq_lintegral_ofReal hint_lhs (Eventually.of_forall (fun _ => le_max_right _ _))
    -- Evaluate RHS via FTC on `[0, m]`:
    let G : ℝ → ℝ := fun θ => fermiL1 d * θ ^ (1 + d.toReal / 2)
    have hG_cont : Continuous G :=
      continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hexp_pos.le))
    have hG_deriv : ∀ θ ∈ Ioo 0 m, HasDerivAt G (fermiDensity d θ) θ := by
      intro θ hθ
      have hd1 := ((hasDerivAt_id' θ).rpow_const (p := 1 + d.toReal / 2)
        (Or.inl hθ.1.ne')).const_mul (fermiL1 d)
      refine hd1.congr_deriv ?_
      unfold fermiL1 fermiDensity
      have hsub : 1 + d.toReal / 2 - 1 = d.toReal / 2 := by ring
      have h2d : 2 + d.toReal ≠ 0 := by linarith
      rw [hsub]
      field_simp [hexp_pos.ne', h2d]
    have hfd_nn : ∀ θ ∈ Ioo 0 m, 0 ≤ fermiDensity d θ := by
      intro θ hθ
      unfold fermiDensity
      have hb : 0 < unitBallVol d := unitBallVol_pos d
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hθ.1.le _)
    have hint_Ioc : IntegrableOn (fermiDensity d) (Ioc 0 m) volume :=
      intervalIntegral.integrableOn_deriv_of_nonneg hG_cont.continuousOn hG_deriv hfd_nn
    have hint_rhs : Integrable (fermiDensity d) ν :=
      hint_Ioc.mono_set Ioo_subset_Ioc_self
    have hftc : (∫ θ, fermiDensity d θ ∂ν) = fermiL1 d * m ^ (1 + d.toReal / 2) := by
      change (∫ θ in Ioo 0 m, fermiDensity d θ) = _
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm_pos.le hG_cont.continuousOn
          hG_deriv ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm_pos.le).2 hint_Ioc)]
      dsimp only [G]
      rw [Real.zero_rpow hexp_pos.ne', mul_zero, sub_zero]
    have hrhs_nn : 0 ≤ᵐ[ν] fermiDensity d :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun θ hθ => hfd_nn θ hθ)
    have hrhs_eq :
        ENNReal.ofReal (fermiL1 d * m ^ (1 + d.toReal / 2)) =
          ∫⁻ θ, ENNReal.ofReal (fermiDensity d θ) ∂ν := by
      rw [← hftc]
      exact ofReal_integral_eq_lintegral_ofReal hint_rhs hrhs_nn
    have heq_enn :
        ENNReal.ofReal (seaExcessMom d m) =
          ENNReal.ofReal (fermiL1 d * m ^ (1 + d.toReal / 2)) :=
      hlhs_eq.trans (hscaled.trans hrhs_eq.symm)
    have hsea_nn : 0 ≤ seaExcessMom d m :=
      integral_nonneg (fun _ => le_max_right _ _)
    have hfermi_nn : 0 ≤ fermiL1 d * m ^ (1 + d.toReal / 2) :=
      mul_nonneg (fermiL1_pos d).le (Real.rpow_nonneg hm_pos.le _)
    exact (ENNReal.ofReal_eq_ofReal_iff hsea_nn hfermi_nn).mp heq_enn

/-- Thermodynamic zero-excess identity `τ_* - κ_d ρ_* + a = 0` for the constants
`kappaConst d`, `rhoStarConst d`, and `exchangeDensity d.toNat` in `HubbardFerro.Model`. -/
theorem tauStarConst_sum_rule (d : Dim) (ha : 0 ≤ exchangeDensity d.toNat) :
    tauStarConst d - kappaConst d * rhoStarConst d + exchangeDensity d.toNat = 0 := by
  have hL1 : 0 < fermiL1 d := fermiL1_pos d
  have hκ_nn : 0 ≤ kappaConst d := by
    unfold kappaConst
    exact Real.rpow_nonneg (div_nonneg ha hL1.le) _
  have hexp_ne : 1 + d.toReal / 2 ≠ 0 := by
    cases d <;> unfold Dim.toReal <;> norm_num
  have hcoeff : (d.toReal / (d.toReal + 2) - 1) = -((1 + d.toReal / 2)⁻¹) := by
    cases d <;> unfold Dim.toReal <;> norm_num
  have hpow_mul :
      kappaConst d * (kappaConst d) ^ (d.toReal / 2) = (kappaConst d) ^ (1 + d.toReal / 2) := by
    rw [← Real.rpow_one_add' hκ_nn hexp_ne]
  have hdiff :
      tauStarConst d - kappaConst d * rhoStarConst d =
        -(fermiL1 d * (kappaConst d) ^ (1 + d.toReal / 2)) := by
    unfold tauStarConst rhoStarConst fermiDensity fermiL1
    have hfactor :
        d.toReal / (d.toReal + 2) * kappaConst d *
            (unitBallVol d / (2 * Real.pi) ^ d.toNat * kappaConst d ^ (d.toReal / 2)) -
          kappaConst d *
            (unitBallVol d / (2 * Real.pi) ^ d.toNat * kappaConst d ^ (d.toReal / 2)) =
        (d.toReal / (d.toReal + 2) - 1) * (unitBallVol d / (2 * Real.pi) ^ d.toNat) *
          (kappaConst d * kappaConst d ^ (d.toReal / 2)) := by
      ring
    rw [hfactor, hcoeff, hpow_mul]
    ring
  have hκ_pow : (kappaConst d) ^ (1 + d.toReal / 2) = exchangeDensity d.toNat / fermiL1 d := by
    unfold kappaConst
    rw [← Real.rpow_mul (div_nonneg ha hL1.le)]
    have hexp_one : 2 / (d.toReal + 2) * (1 + d.toReal / 2) = 1 := by
      cases d <;> unfold Dim.toReal <;> norm_num
    rw [hexp_one, Real.rpow_one]
  rw [hdiff, hκ_pow, mul_div_cancel₀ _ hL1.ne']
  ring

theorem seaExcessMom_kappaConst (d : Dim) (ha : 0 ≤ exchangeDensity d.toNat) :
    seaExcessMom d (kappaConst d) = exchangeDensity d.toNat := by
  have hL1 : 0 < fermiL1 d := fermiL1_pos d
  have hκ_nn : 0 ≤ kappaConst d := Real.rpow_nonneg (div_nonneg ha hL1.le) _
  rw [seaExcessMom_eq_fermiL1 d hκ_nn]
  unfold kappaConst
  rw [← Real.rpow_mul (div_nonneg ha hL1.le)]
  have hexp_one : 2 / (d.toReal + 2) * (1 + d.toReal / 2) = 1 := by
    cases d <;> unfold Dim.toReal <;> norm_num
  rw [hexp_one, Real.rpow_one, mul_div_cancel₀ _ hL1.ne']

theorem seaKineticMom_kappaConst (d : Dim) (ha : 0 ≤ exchangeDensity d.toNat) :
    seaKineticMom d (kappaConst d) = tauStarConst d := by
  have h1 := seaKineticMom_sub_mul_add_excess d (kappaConst d)
  rw [seaDensityMom_kappaConst d ha, seaExcessMom_kappaConst d ha] at h1
  have h2 := tauStarConst_sum_rule d ha
  linarith

/-- Concrete Lemma 3.1 Equation (3.2) specialized to the physical chemical potential
`κ = HubbardFerro.kappaConst d`, particle density `ρ_* = HubbardFerro.rhoStarConst d`,
and exchange density `a = HubbardCoexistence.exchangeDensity d.toNat`. -/
theorem slowSea_excess_density_kappaConst_le {d : Dim} {ι : Type*}
    (P : SpinPartition d ι) {ψ : Space d → ℝ} (hψ_supp : tsupport ψ ⊆ P.D)
    (ha : 0 ≤ exchangeDensity d.toNat) (x : Space d)
    (hdn : x ∈ tsupport ψ → DifferentiableAt ℝ P.n x)
    (hdψ : x ∈ tsupport ψ → DifferentiableAt ℝ ψ x)
    (hdθ : x ∈ tsupport ψ → ∀ k : ι, DifferentiableAt ℝ (P.θ k) x) :
    let fk := fun k => modulatedSpinor P.D P.n P.θ ψ k
    let ρ_x := ∑' k : ι,
      ∫ p in fermiBall d (kappaConst d), ‖seaWave (fk k) p x‖ ^ 2
        ∂(HubbardPlane.momMeasure d.toNat)
    let t_x := ∑' k : ι,
      ∫ p in fermiBall d (kappaConst d),
        pauliKineticDensity d (P.n x) (seaWave (fk k) p) x
        ∂(HubbardPlane.momMeasure d.toNat)
    ρ_x = rhoStarConst d * (ψ x) ^ 2 ∧
    t_x - kappaConst d * ρ_x + exchangeDensity d.toNat * (ψ x) ^ 2 ≤
      rhoStarConst d * (gradSq ψ x + (1 / 3 : ℝ) * (ψ x) ^ 2 * gradSq P.n x +
        (ψ x) ^ 2 * ∑' k : ι, gradSq (P.θ k) x) := by
  have h := slowSea_excess_density_le P hψ_supp (kappaConst d) x hdn hdψ hdθ
  simpa only [seaDensityMom_kappaConst d ha, seaExcessMom_kappaConst d ha] using h

end HubbardFerroConstants

end RoundDrop.SpinFrame
