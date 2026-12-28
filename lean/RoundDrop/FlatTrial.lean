-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Dirichlet
public import HubbardRegion.Gram.Projection
public import HubbardRegion.Witness
public import OptimalBalls.Perimeter

@[expose] public section
noncomputable section
namespace RoundDrop.Flat

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open OptimalBalls

variable {d : Dim} {n : ℕ} {Ω : Set (Space d)}

/-- Polarizing a scalar Dirichlet family along one fixed spinor costs at most
its Dirichlet energy plus the volume charge for the enclosing set. -/
private lemma polarized_cost (hvol : volume Ω ≠ ⊤) {v : Fin n → Space d → ℂ}
    (hv : ∀ i, v i ∈ testFunctions Ω)
    (ho : ∀ i k, ip (v i) (v k) = Set.indicator {i} (fun _ => 1) k) :
    energyAt d n ≤ (∑ i, OptimalBalls.energy (v i)) + aCost d * volume.real Ω := by
  let f := fun i x => v i x • spinUp
  let F : Tuple d n := ⟨f, fun i a x => fderiv ℝ (f i) x (axis (d := d) a)⟩
  have hs (i) : ContDiff ℝ ∞ (f i) := (hv i).1.smul contDiff_const
  have h1 : SobolevTuple (whole d) F := by
    intro i
    have hc : HasCompactSupport (f i) := (hv i).2.1.smul_right
    refine ⟨(hs i).continuous.memLp_of_hasCompactSupport (μ := volume) hc, fun a => ⟨?_, ?_⟩⟩
    · exact ((hs i).continuous_fderiv (by simp) |>.clm_apply
        (continuous_const (y := axis (d := d) a))).memLp_of_hasCompactSupport
          (μ := volume) (hc.fderiv_apply ℝ _)
    · exact weakPartial_of_C1 _ ((hs i).of_le (by simp))
  have hu : ⟪spinUp, spinUp⟫_ℂ = 1 := by
    simp [inner_self_eq_norm_sq_to_K, spinUp_norm]
  have hg : gram (whole d) F = 1 := by
    ext i k
    change (∫ x, ⟪v i x • spinUp, v k x • spinUp⟫_ℂ) = _
    simp only [inner_smul_left]
    simp only [inner_smul_right, hu, mul_one, Matrix.one_apply]
    change ip (v i) (v k) = _
    rw [ho]
    by_cases hik : i = k
    · simp [hik]
    · simp [Set.indicator, hik, Ne.symm hik]
  have hl (x) : Ortho.LineAt F x spinUp := fun i => ⟨v i x, rfl⟩
  have hsub : phase F ⊆ Ω := by
    intro x hx
    by_contra hn
    have hz (i) : v i x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hn ((hv i).2.2 h))
    simp [phase, density, F, f, hz] at hx
  have hm : MeasurableSet (phase F) := by
    have hd : Continuous (density F) := continuous_finsetSum _ fun i _ =>
      (hs i).continuous.norm.pow 2
    exact (isOpen_lt continuous_const hd).measurableSet
  have hgrad (i a x) : F.grad i a x = pd a (v i) x • spinUp := by
    simp only [F, f, fderiv_smul_const ((hv i).1.differentiable (by simp) x),
      ContinuousLinearMap.smulRight_apply, pd, axis]
  have he : Set.EqOn (kineticDensity F) (fun x => ∑ i, gradSq (v i) x) (phase F) := by
    intro x hx
    have hfix (i a) : project F x (F.grad i a x) = F.grad i a x := by
      rw [Ortho.projected_unit hx spinUp_norm (hl x), hgrad, inner_smul_right, hu, mul_one]
    simp only [kineticDensity, hfix, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero]
    simp only [gradSq, hgrad, norm_smul, spinUp_norm, mul_one]
  have hi (i) : Integrable (gradSq (v i)) volume := by
    refine integrable_finsetSum _ fun a _ => ?_
    have h := (show MemLp (F.grad i a) 2 volume from ((h1 i).2 a).1).integrable_norm_pow
      (p := 2) (by decide)
    simpa only [hgrad, norm_smul, spinUp_norm, mul_one] using h
  have hsum : Integrable (fun x => ∑ i, gradSq (v i) x) volume :=
    integrable_finsetSum _ fun i _ => hi i
  have hc : Competitor (whole d) F :=
    ⟨⟨h1, hg, Eventually.of_forall fun x => ⟨spinUp, hl x⟩⟩,
      measure_ne_top_of_subset hsub hvol, hsum.integrableOn.congr_fun he.symm hm⟩
  have ha := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat
    (by cases d <;> decide)).2
  refine (cost_le hc).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
    (measureReal_mono hsub hvol) ha.le))
  change (∫ x in phase F, kineticDensity F x) ≤ _
  rw [setIntegral_congr_fun hm he]
  refine (setIntegral_le_integral hsum (Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
  exact integral_finsetSum _ fun i _ => hi i

private lemma mass_one {u : Space d → ℂ} (h : ip u u = 1) : mass u = 1 := by
  have e : ip u u = (mass u : ℂ) := by
    unfold ip mass
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change (starRingEnd ℂ) (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.conj_mul', Complex.ofReal_pow])
  rw [e] at h
  exact_mod_cast h

/-- Retain only positive contributions at κ. The same family gives a lower
bound for the Riesz mean at every other spectral parameter. -/
private lemma select_family (hd : 1 ≤ d.toNat) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) (κ : ℝ) :
    ∃ n : ℕ, ∃ v : Fin n → Space d → ℂ, (∀ i, v i ∈ testFunctions Ω) ∧
      (∀ i k, ip (v i) (v k) = Set.indicator {i} (fun _ => 1) k) ∧
      rieszMean 1 Ω κ - 1 ≤ κ * n - ∑ i, OptimalBalls.energy (v i) ∧
      ∀ θ : ℝ, θ * n - ∑ i, OptimalBalls.energy (v i) ≤ rieszMean 1 Ω θ := by
  obtain ⟨N, u, hu, ho, hopt⟩ := exists_nearly_optimal hd hΩ hne hvol κ one_pos
  let S := Finset.univ.filter fun i => OptimalBalls.energy (u i) < κ
  let v := fun i : Fin S.card => u (S.equivFin.symm i).val
  have hv (i) : v i ∈ testFunctions Ω := hu _
  have horth (i k) : ip (v i) (v k) = Set.indicator {i} (fun _ => 1) k := by
    unfold v
    rw [ho]
    simp [Set.indicator]
  refine ⟨S.card, v, hv, horth, ?_, fun θ => ?_⟩
  · have he : (∑ i, max (κ - OptimalBalls.energy (u i)) 0) =
        ∑ i, (κ - OptimalBalls.energy (v i)) := by
      unfold v
      rw [Equiv.sum_comp S.equivFin.symm (fun i : S => κ - OptimalBalls.energy (u i.val)),
        Finset.sum_coe_sort S (fun i => κ - OptimalBalls.energy (u i))]
      unfold S
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split
      · next h => exact max_eq_left (sub_nonneg.mpr h.le)
      · next h => exact max_eq_right (sub_nonpos.mpr (not_lt.mp h))
    have h := hopt κ le_rfl
    rw [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm (S.card : ℝ)] at h
    exact sub_le_iff_le_add.mpr h
  · have hmass (i) : mass (v i) = 1 := mass_one (by simp [horth])
    have h := IsBessel.le_rieszMean hd hΩ hne hvol (isBessel_of_orthonormal hv horth) θ
    simp only [hmass, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm (S.card : ℝ) θ] at h
    exact h

theorem trial (d : Dim) : Trial d := by
  intro t ht
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  let Ω := dilate t (unitBall d.toNat)
  have hΩ : IsOpen Ω := isOpen_dilate ht Metric.isOpen_ball
  have hne : Ω.Nonempty := ⟨0, by
    change t⁻¹ • (0 : Space d) ∈ unitBall d.toNat
    rw [smul_zero]
    exact Metric.mem_ball_self (unitRadius_pos hd)⟩
  have hvol : volume Ω = ENNReal.ofReal (t ^ d.toNat) := by
    unfold Ω
    rw [volume_dilate ht, volume_unitBall hd, mul_one]
  have hfin : volume Ω ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  obtain ⟨n, v, hv, ho, hk, hb⟩ := select_family hd hΩ hne hfin (kappaConst d)
  refine ⟨n, ?_, fun θ _ => ?_⟩
  · have h := polarized_cost hfin hv ho
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (pow_nonneg ht.le _)] at h
    change energyAt d n - kappaConst d * n ≤ aCost d * t^d.toNat -
      rieszMean 1 Ω (kappaConst d) + 1
    linarith only [h, hk]
  · change rieszMean 1 Ω (kappaConst d) - 1 - (kappaConst d - θ)*n ≤ rieszMean 1 Ω θ
    linarith only [hk, hb θ]

end RoundDrop.Flat
