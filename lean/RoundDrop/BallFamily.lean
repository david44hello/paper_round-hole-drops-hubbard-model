-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RoundDrop.BallFamily

/-- Euclidean space `ℝ^d`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Coefficient space `(a, b, c) ∈ ℝ × ℝ^d × ℝ` for quadratic polynomials
`q(x) = a ‖x‖^2 + ⟪b, x⟫ + c`. -/
abbrev Coeff (d : ℕ) : Type := ℝ × Space d × ℝ

/-- For `d ≥ 2`, `EuclideanSpace ℝ (Fin d)` is nontrivial. -/
lemma nontrivial_space {d : ℕ} (hd : 2 ≤ d) : Nontrivial (Space d) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), ?_⟩
  intro h
  have h0 : (0 : Space d) ⟨0, by omega⟩ =
      (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : Space d) ⟨0, by omega⟩ :=
    congr_arg (fun v : Space d => v ⟨0, by omega⟩) h
  simp at h0

/-- The quadratic function `q(p, x) = a ‖x‖^2 + ⟪b, x⟫ + c` associated to `p = (a, b, c)`. -/
def quadForm {d : ℕ} (p : Coeff d) (x : Space d) : ℝ :=
  p.1 * ‖x‖ ^ 2 + inner ℝ p.2.1 x + p.2.2

/-- Continuity of `quadForm p`. -/
lemma continuous_quadForm {d : ℕ} (p : Coeff d) : Continuous (quadForm p) :=
  ((continuous_const.mul (continuous_norm.pow 2)).add
    (continuous_const.inner continuous_id)).add continuous_const

/-- Uniform Lipschitz bound on `quadForm` in the parameter `p` over `Metric.ball 0 R`. -/
lemma abs_quadForm_sub_le {d : ℕ} {R : ℝ} (p q : Coeff d)
    {x : Space d} (hx : x ∈ Metric.ball (0 : Space d) R) :
    |quadForm p x - quadForm q x| ≤ (R ^ 2 + R + 1) * ‖p - q‖ := by
  have hxR : ‖x‖ ≤ R := le_of_lt (mem_ball_zero_iff.mp hx)
  have hxR2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxR 2
  have ha : |p.1 - q.1| ≤ ‖p - q‖ := norm_fst_le (p - q)
  have hb : ‖p.2.1 - q.2.1‖ ≤ ‖p - q‖ :=
    (norm_fst_le (p - q).2).trans (norm_snd_le (p - q))
  have hc : |p.2.2 - q.2.2| ≤ ‖p - q‖ :=
    (norm_snd_le (p - q).2).trans (norm_snd_le (p - q))
  have hdiff : quadForm p x - quadForm q x =
      (p.1 - q.1) * ‖x‖ ^ 2 + inner ℝ (p.2.1 - q.2.1) x + (p.2.2 - q.2.2) := by
    simp only [quadForm, inner_sub_left]
    ring
  rw [hdiff]
  have h1 : |(p.1 - q.1) * ‖x‖ ^ 2| ≤ ‖p - q‖ * R ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
    exact mul_le_mul ha hxR2 (sq_nonneg ‖x‖) (norm_nonneg (p - q))
  have h2 : |inner ℝ (p.2.1 - q.2.1) x| ≤ ‖p - q‖ * R :=
    (abs_real_inner_le_norm (p.2.1 - q.2.1) x).trans
      (mul_le_mul hb hxR (norm_nonneg x) (norm_nonneg (p - q)))
  calc
    |(p.1 - q.1) * ‖x‖ ^ 2 + inner ℝ (p.2.1 - q.2.1) x + (p.2.2 - q.2.2)|
        ≤ |(p.1 - q.1) * ‖x‖ ^ 2 + inner ℝ (p.2.1 - q.2.1) x| + |p.2.2 - q.2.2| :=
      abs_add_le _ _
    _ ≤ |(p.1 - q.1) * ‖x‖ ^ 2| + |inner ℝ (p.2.1 - q.2.1) x| + |p.2.2 - q.2.2| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ‖p - q‖ * R ^ 2 + ‖p - q‖ * R + ‖p - q‖ := by
      linarith [h1, h2, hc]
    _ = (R ^ 2 + R + 1) * ‖p - q‖ := by ring

/-- Every level set `{x | quadForm p x = s}` with `‖p‖ = 1` and `|s| ≤ 1 / 2` has Lebesgue
measure zero: it is contained in a sphere (`p.1 ≠ 0`), an affine hyperplane (`p.1 = 0`,
`p.2.1 ≠ 0`), or the empty set (`p.1 = 0`, `p.2.1 = 0`, hence `|p.2.2| = 1 > |s|`). -/
lemma volume_quadForm_eq_zero {d : ℕ} (hd : 2 ≤ d) {p : Coeff d} (hp : ‖p‖ = 1)
    {s : ℝ} (hs : |s| ≤ 1 / 2) :
    volume {x : Space d | quadForm p x = s} = 0 := by
  have : Nontrivial (Space d) := nontrivial_space hd
  by_cases ha : p.1 = 0
  · by_cases hb : p.2.1 = 0
    · have hc : |p.2.2| = 1 := by
        have hnorm := hp
        rw [Prod.norm_def, Prod.norm_def, ha, hb, norm_zero, norm_zero] at hnorm
        simpa [Real.norm_eq_abs] using hnorm
      have hempty : {x : Space d | quadForm p x = s} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, quadForm, ha, hb,
          zero_mul, inner_zero_left, zero_add]
        intro hcs
        have : |s| = 1 := by rw [← hcs, hc]
        linarith
      rw [hempty, measure_empty]
    · let b : Space d := p.2.1
      have hb_sq : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
      let K : Submodule ℝ (Space d) :=
        { carrier := {v : Space d | inner ℝ b v = 0}
          add_mem' := fun {u v} hu hv => by
            rw [mem_ofPred_eq] at hu hv ⊢
            rw [inner_add_right, hu, hv, add_zero]
          zero_mem' := by simp only [mem_ofPred_eq, inner_zero_right]
          smul_mem' := fun c {v} hv => by
            rw [mem_ofPred_eq] at hv ⊢
            rw [real_inner_smul_right, hv, mul_zero] }
      have hK_ne : K ≠ ⊤ := by
        intro htop
        have hbK : b ∈ K := htop ▸ Submodule.mem_top
        have hb0 : inner ℝ b b = 0 := hbK
        rw [real_inner_self_eq_norm_sq] at hb0
        exact hb_sq hb0
      let x₀ : Space d := ((s - p.2.2) / ‖b‖ ^ 2) • b
      have hsub : {x : Space d | quadForm p x = s} ⊆
          (fun x : Space d => x + (-x₀)) ⁻¹' (K : Set (Space d)) := by
        intro x hx
        simp only [mem_ofPred_eq, quadForm, ha, zero_mul, zero_add] at hx
        change inner ℝ b (x + (-x₀)) = 0
        rw [inner_add_right, inner_neg_right]
        simp only [x₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
        rw [div_mul_cancel₀ _ hb_sq]
        linarith
      have hnull : volume ((fun x : Space d => x + (-x₀)) ⁻¹' (K : Set (Space d))) = 0 := by
        rw [measure_preimage_add_right, Measure.addHaar_submodule volume K hK_ne]
      exact measure_mono_null hsub hnull
  · let z₀ : Space d := (-(1 / (2 * p.1))) • p.2.1
    let Δ : ℝ := ‖z₀‖ ^ 2 - (p.2.2 - s) / p.1
    have hsub : {x : Space d | quadForm p x = s} ⊆ Metric.sphere z₀ (Real.sqrt Δ) := by
      intro x hx
      simp only [mem_ofPred_eq, quadForm] at hx
      have h_mul : p.1 * (‖x - z₀‖ ^ 2 - Δ) = 0 := by
        rw [norm_sub_sq_real]
        simp only [z₀, Δ, real_inner_smul_right, real_inner_comm p.2.1 x]
        field_simp [ha]
        linarith
      have hsq : ‖x - z₀‖ ^ 2 = Δ := by
        rcases mul_eq_zero.mp h_mul with h0 | h0
        · exact absurd h0 ha
        · linarith
      rw [Metric.mem_sphere, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - z₀)), hsq]
    exact measure_mono_null hsub (Measure.addHaar_sphere volume z₀ (Real.sqrt Δ))

/-- Strict quadratic sublevel set inside `D = Metric.ball 0 R`. -/
def sublevel {d : ℕ} (R : ℝ) (p : Coeff d) (s : ℝ) : Set (Space d) :=
  Metric.ball (0 : Space d) R ∩ {x : Space d | quadForm p x < s}

lemma isOpen_sublevel {d : ℕ} (R : ℝ) (p : Coeff d) (s : ℝ) :
    IsOpen (sublevel R p s) :=
  Metric.isOpen_ball.inter (isOpen_lt (continuous_quadForm p) continuous_const)

lemma measurableSet_sublevel {d : ℕ} (R : ℝ) (p : Coeff d) (s : ℝ) :
    MeasurableSet (sublevel R p s) :=
  (isOpen_sublevel R p s).measurableSet

lemma sublevel_subset_ball {d : ℕ} (R : ℝ) (p : Coeff d) (s : ℝ) :
    sublevel R p s ⊆ Metric.ball (0 : Space d) R :=
  inter_subset_left

/-- The frontier of `sublevel R p s` lies in the union of the outer sphere and the `s`-level set
of `quadForm p`. -/
lemma frontier_sublevel_subset {d : ℕ} (R : ℝ) (p : Coeff d) (s : ℝ) :
    frontier (sublevel R p s) ⊆
      Metric.sphere (0 : Space d) R ∪ {x : Space d | quadForm p x = s} := by
  intro x hx
  rw [frontier, Set.mem_sdiff, (isOpen_sublevel R p s).interior_eq] at hx
  rcases hx with ⟨hx_cl, hx_not⟩
  have hx_cb : x ∈ Metric.closedBall (0 : Space d) R :=
    closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall hx_cl
  have hx_le : quadForm p x ≤ s := by
    have hcl : x ∈ {y : Space d | quadForm p y ≤ s} :=
      closure_minimal
        (inter_subset_right.trans fun y (hy : quadForm p y < s) => le_of_lt hy)
        (isClosed_le (continuous_quadForm p) continuous_const) hx_cl
    exact hcl
  rw [Metric.mem_closedBall] at hx_cb
  rcases lt_or_eq_of_le hx_cb with hlt | heq
  · right
    rcases lt_or_eq_of_le hx_le with hq_lt | hq_eq
    · exfalso
      exact hx_not ⟨hlt, hq_lt⟩
    · exact hq_eq
  · left
    exact heq

/-- For `‖p‖ = 1` and `|s| ≤ 1 / 2`, `sublevel R p s` has null frontier. -/
lemma volume_frontier_sublevel {d : ℕ} (hd : 2 ≤ d) (R : ℝ) {p : Coeff d} (hp : ‖p‖ = 1)
    {s : ℝ} (hs : |s| ≤ 1 / 2) :
    volume (frontier (sublevel R p s)) = 0 := by
  have : Nontrivial (Space d) := nontrivial_space hd
  refine measure_mono_null (frontier_sublevel_subset R p s) ?_
  exact measure_union_null (Measure.addHaar_sphere volume (0 : Space d) R)
    (volume_quadForm_eq_zero hd hp hs)

/-- For each normalized parameter `p` (`‖p‖ = 1`), continuity of measure from above yields a
threshold `δ ∈ (0, 1 / 2]` such that the strip `sublevel R p δ \ sublevel R p (-δ)` has volume
at most `ε`. -/
lemma exists_good_delta {d : ℕ} (hd : 2 ≤ d) (R : ℝ) {ε : ℝ} (he : 0 < ε)
    {p : Coeff d} (hp : ‖p‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      volume (sublevel R p δ \ sublevel R p (-δ)) ≤ ENNReal.ofReal ε := by
  let δSeq : ℕ → ℝ := fun n => 1 / (2 * ((n : ℝ) + 1))
  let stripSeq : ℕ → Set (Space d) := fun n =>
    Metric.ball (0 : Space d) R ∩ {x : Space d | |quadForm p x| ≤ δSeq n}
  have hmeas : ∀ n, NullMeasurableSet (stripSeq n) volume := fun n =>
    (Metric.isOpen_ball.measurableSet.inter
      (isClosed_le (continuous_quadForm p).abs continuous_const).measurableSet).nullMeasurableSet
  have hanti : Antitone stripSeq := by
    intro m n hmn x hx
    refine ⟨hx.1, mem_ofPred_eq.mpr ((mem_ofPred_eq.mp hx.2).trans ?_)⟩
    dsimp only [δSeq]
    have hm_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    have hmn_cast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact one_div_le_one_div_of_le hm_pos (by linarith)
  have hfin : ∃ n, volume (stripSeq n) ≠ ⊤ :=
    ⟨0, ne_of_lt ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)⟩
  have hinter_sub : (⋂ n, stripSeq n) ⊆ {x : Space d | quadForm p x = 0} := by
    intro x hx
    rw [mem_iInter] at hx
    rw [mem_ofPred_eq]
    by_contra hne
    have hpos : 0 < |quadForm p x| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |quadForm p x|)
    have hn1 : 1 < (n : ℝ) * |quadForm p x| := (div_lt_iff₀ hpos).mp hn
    have hx_n : |quadForm p x| ≤ 1 / (2 * ((n : ℝ) + 1)) := mem_ofPred_eq.mp (hx n).2
    have hn2 : |quadForm p x| * (2 * ((n : ℝ) + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp hx_n
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hinter_null : volume (⋂ n, stripSeq n) = 0 :=
    measure_mono_null hinter_sub
      (volume_quadForm_eq_zero hd hp (by norm_num : |(0 : ℝ)| ≤ 1 / 2))
  have htend : Tendsto (volume ∘ stripSeq) atTop (𝓝 0) := by
    rw [← hinter_null]
    exact tendsto_measure_iInter_atTop hmeas hanti hfin
  have hev : ∀ᶠ n in atTop, volume (stripSeq n) < ENNReal.ofReal ε :=
    htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr he))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨δSeq n, by dsimp [δSeq]; positivity, ?_, ?_⟩
  · dsimp only [δSeq]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · have hdiff_sub : sublevel R p (δSeq n) \ sublevel R p (-δSeq n) ⊆ stripSeq n := by
      intro x hx
      rcases hx with ⟨⟨hxD, hlt⟩, hnot⟩
      have hlt' : quadForm p x < δSeq n := mem_ofPred_eq.mp hlt
      refine ⟨hxD, mem_ofPred_eq.mpr (abs_le.mpr ⟨?_, le_of_lt hlt'⟩)⟩
      by_contra hlt_neg
      exact hnot ⟨hxD, mem_ofPred_eq.mpr (lt_of_not_ge hlt_neg)⟩
    exact (measure_mono hdiff_sub).trans (le_of_lt hn)

/-- Finite bracketing family for Euclidean balls intersected with `D = Metric.ball 0 R`
(Theorem 1.2, Step 4). -/
theorem brackets {d : ℕ} (hd : 2 ≤ d) {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    let E := EuclideanSpace ℝ (Fin d)
    let D := Metric.ball (0 : E) R
    ∃ F : Finset (Set E), (∀ A ∈ F, MeasurableSet A ∧ A ⊆ D ∧ volume (frontier A) = 0) ∧
      ∀ (z : E) (t : ℝ), ∃ A ∈ F, ∃ B ∈ F, A ⊆ Metric.ball z t ∩ D ∧
        Metric.ball z t ∩ D ⊆ B ∧ volume (B \ A) ≤ ENNReal.ofReal ε := by
  classical
  dsimp only
  let S : Set (Coeff d) := Metric.sphere (0 : Coeff d) 1
  have hM_pos : 0 < R ^ 2 + R + 1 := by positivity
  have h_ex : ∀ p : S, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      volume (sublevel R p.1 δ \ sublevel R p.1 (-δ)) ≤ ENNReal.ofReal ε := fun p =>
    exists_good_delta hd R he (mem_sphere_zero_iff_norm.mp p.2)
  let δ : S → ℝ := fun p => Classical.choose (h_ex p)
  have hδ_pos : ∀ p : S, 0 < δ p := fun p => (Classical.choose_spec (h_ex p)).1
  have hδ_le : ∀ p : S, δ p ≤ 1 / 2 := fun p => (Classical.choose_spec (h_ex p)).2.1
  have hδ_vol : ∀ p : S,
      volume (sublevel R p.1 (δ p) \ sublevel R p.1 (-δ p)) ≤ ENNReal.ofReal ε :=
    fun p => (Classical.choose_spec (h_ex p)).2.2
  let rad : S → ℝ := fun p => δ p / (R ^ 2 + R + 1)
  have hrad_pos : ∀ p : S, 0 < rad p := fun p => div_pos (hδ_pos p) hM_pos
  have hcover : S ⊆ ⋃ p : S, Metric.ball p.1 (rad p) := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrad_pos ⟨q, hq⟩)⟩
  obtain ⟨pts, hpts⟩ :=
    (isCompact_sphere (0 : Coeff d) 1).elim_finite_subcover
      (fun p : S => Metric.ball p.1 (rad p))
      (fun _ => Metric.isOpen_ball)
      hcover
  let F : Finset (Set (Space d)) :=
    insert ∅ (pts.image (fun p : S => sublevel R p.1 (-δ p)) ∪
      pts.image (fun p : S => sublevel R p.1 (δ p)))
  refine ⟨F, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · refine ⟨MeasurableSet.empty, empty_subset _, ?_⟩
      simp
    · rcases Finset.mem_union.mp hA' with hA_neg | hA_pos
      · rcases Finset.mem_image.mp hA_neg with ⟨p, _, rfl⟩
        have hs : |-δ p| ≤ 1 / 2 := by
          rw [abs_neg, abs_of_pos (hδ_pos p)]
          exact hδ_le p
        exact ⟨measurableSet_sublevel R p.1 (-δ p),
          sublevel_subset_ball R p.1 (-δ p),
          volume_frontier_sublevel hd R (mem_sphere_zero_iff_norm.mp p.2) hs⟩
      · rcases Finset.mem_image.mp hA_pos with ⟨p, _, rfl⟩
        have hs : |δ p| ≤ 1 / 2 := by
          rw [abs_of_pos (hδ_pos p)]
          exact hδ_le p
        exact ⟨measurableSet_sublevel R p.1 (δ p),
          sublevel_subset_ball R p.1 (δ p),
          volume_frontier_sublevel hd R (mem_sphere_zero_iff_norm.mp p.2) hs⟩
  · intro z t
    rcases le_or_gt t 0 with ht | ht
    · have hempty : Metric.ball z t = ∅ := Metric.ball_eq_empty.mpr ht
      refine ⟨∅, Finset.mem_insert_self _ _, ∅, Finset.mem_insert_self _ _,
        empty_subset _, ?_, ?_⟩
      · simp [hempty]
      · simp
    · let raw : Coeff d := (1, (-2 : ℝ) • z, ‖z‖ ^ 2 - t ^ 2)
      have hraw_ne : raw ≠ 0 := by
        intro h0
        have : (1 : ℝ) = 0 := congr_arg Prod.fst h0
        norm_num at this
      have hraw_pos : 0 < ‖raw‖ := norm_pos_iff.mpr hraw_ne
      let qStar : Coeff d := ‖raw‖⁻¹ • raw
      have hqStar_mem : qStar ∈ S := by
        rw [mem_sphere_zero_iff_norm]
        simp only [qStar, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        exact inv_mul_cancel₀ (ne_of_gt hraw_pos)
      have hqStar_cov := hpts hqStar_mem
      rw [mem_iUnion₂] at hqStar_cov
      rcases hqStar_cov with ⟨p, hp_mem, hqp_dist⟩
      rw [Metric.mem_ball, dist_eq_norm] at hqp_dist
      have hlip_bound : (R ^ 2 + R + 1) * ‖qStar - p.1‖ < δ p := by
        have h1 : ‖qStar - p.1‖ < δ p / (R ^ 2 + R + 1) := hqp_dist
        have h2 : ‖qStar - p.1‖ * (R ^ 2 + R + 1) < δ p := (lt_div_iff₀ hM_pos).mp h1
        linarith
      have hqStar_eval : ∀ x : Space d, x ∈ Metric.ball z t ↔ quadForm qStar x < 0 := by
        intro x
        have hform : quadForm qStar x = ‖raw‖⁻¹ * (‖x - z‖ ^ 2 - t ^ 2) := by
          simp only [quadForm, qStar, raw, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            smul_smul, real_inner_smul_left]
          rw [norm_sub_sq_real, real_inner_comm z x]
          ring
        rw [hform, mul_neg_iff]
        have hinv_pos : 0 < ‖raw‖⁻¹ := inv_pos.mpr hraw_pos
        have hinv_not_neg : ¬ ‖raw‖⁻¹ < 0 := not_lt.mpr (le_of_lt hinv_pos)
        simp only [hinv_pos, true_and, hinv_not_neg, false_and, or_false, sub_neg]
        rw [Metric.mem_ball, dist_eq_norm, sq_lt_sq, abs_of_nonneg (norm_nonneg (x - z)),
          abs_of_pos ht]
      let A : Set (Space d) := sublevel R p.1 (-δ p)
      let B : Set (Space d) := sublevel R p.1 (δ p)
      have hA_mem : A ∈ F :=
        Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp_mem))
      have hB_mem : B ∈ F :=
        Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp_mem))
      refine ⟨A, hA_mem, B, hB_mem, ?_, ?_, hδ_vol p⟩
      · intro x hx
        rcases hx with ⟨hxD, hx_lt⟩
        have hx_lt' : quadForm p.1 x < -δ p := mem_ofPred_eq.mp hx_lt
        refine ⟨(hqStar_eval x).mpr ?_, hxD⟩
        have hclose : |quadForm qStar x - quadForm p.1 x| < δ p :=
          (abs_quadForm_sub_le qStar p.1 hxD).trans_lt hlip_bound
        have hupper : quadForm qStar x - quadForm p.1 x < δ p := (abs_lt.mp hclose).2
        linarith
      · intro x hx
        rcases hx with ⟨hx_ball, hxD⟩
        have hq_neg : quadForm qStar x < 0 := (hqStar_eval x).mp hx_ball
        have hclose : |quadForm qStar x - quadForm p.1 x| < δ p :=
          (abs_quadForm_sub_le qStar p.1 hxD).trans_lt hlip_bound
        have hlower : -(δ p) < quadForm qStar x - quadForm p.1 x := (abs_lt.mp hclose).1
        exact ⟨hxD, mem_ofPred_eq.mpr (by linarith)⟩

end RoundDrop.BallFamily
