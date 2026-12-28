-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Event
public import HubbardRegion.Joint.Sequence
public import HubbardRegion.Cubature.Result

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

/-- The actual law before discarding the part outside the measured cells. -/
def weightsOf (u : Label d j s) (X : Finset (Sites d s)) := ‖u.f X‖^2

lemma weightsOf_sum (u : Label d j s) : Weights (weightsOf u) :=
  ⟨fun _ => sq_nonneg _,u.norm.unit⟩

open Classical in
def chance (u : Label d j s) (A : Finset (Sites d s) → Prop) :=
  mean (weightsOf u) (fun X => if A X then 1 else 0)

lemma chance_range (u : Label d j s) (A : Finset (Sites d s) → Prop) :
    chance u A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(weightsOf_sum u).le_mean fun _ => by split <;> norm_num,
    (weightsOf_sum u).mean_le fun _ => by split <;> norm_num⟩

/-- Keep the label and domain alongside the signed joint readout, so that
arbitrary lattice events are still available after choosing a component. -/
structure Batch (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) (l : Period) (k : ℕ) where
  ensemble : Joint.Ensemble d j s ρ l k
  label : Fin ensemble.data.count → Label d j s
  cells : Fin ensemble.data.count → Finset (Sites d s)
  kernel : ∀ i, ensemble.data.kernel i = (label i).kernel (cells i)
  exact : ∀ X, holeSetProb ρ X = mean ensemble.data.mass (fun i => weightsOf (label i) X)

lemma batch_exists (hj : 1 ≤ j) {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)}
    (ht : Scaling d t (𝓝 l.val)) (hσ : ∀ n, Projected d j (t n) (σ n))
    {E : ℝ} (hE : 0 ≤ E) (he : ∀ n, scaledState d j (t n) (σ n) ≤ E) (k : ℕ) :
    ∀ᶠ n in atTop, Nonempty (Batch d j (t n) (σ n) l k) := by
  have hl := l.property
  have ha : 0 < l.val/2 := by positivity
  have hA : 0 < l.val+1 := by positivity
  obtain ⟨ε,he',hb⟩ := choose_budget d k E
  obtain ⟨C,R₁,hc,ho⟩ := one_body_estimate d j k _ ε ha he'
  obtain ⟨r,hr,hr',hcst⟩ := hb C
  obtain ⟨R₂,hm⟩ := Joint.provide d j hj ha hA hE hr
  filter_upwards [ht.1.eventually (eventually_ge_atTop R₁),
    ht.1.eventually (eventually_ge_atTop R₂),ht.2.eventually_const_lt (half_lt_self hl),
    ht.2.eventually_lt_const (show l.val < l.val+1 by linarith)] with n hn hn' ha' hA'
  have h₁ := (le_div_iff₀ ((t n).R_pos d)).mp ha'.le
  have h₂ := (div_le_iff₀ ((t n).R_pos d)).mp hA'.le
  obtain ⟨p⟩ := hm (t n) _ hn' h₁ h₂ (hσ n) (he n)
  obtain ⟨c,hs,href⟩ := ho (t n) hn h₁
  let q := fun i => Classical.choice (href _ (p.result.proj i))
  let b : Joint.Ensemble d j (t n) (σ n) l k :=
    ⟨Joint.sample p q he' hc hs (he n) hr' hcst,p.width,p.read.pos,p.read.fit,
      p.small.trans (mul_le_mul_of_nonneg_right hr' ((t n).R_pos d).le),p.loss,fun _ => rfl,
      Joint.phases p q l,fun i => Orbital.law_marginal (selected p.result q i).norm
        (selected p.result q i).unit l _,Joint.mean_sites p q,by
          intro G hG g δ hd hosc
          have h := Joint.compare_joint p.read G g hd hosc
          rw [← Joint.tests_refined p q G hG g] at h
          exact h⟩
  refine ⟨⟨b,selected p.result q,domain p.result q,fun i => rfl,fun X => ?_⟩⟩
  rw [p.result.law]
  simp_rw [fun i => (q i).law X]
  exact (total p.result q (fun i a => ‖((q i).data a).f X‖^2)).symm

lemma Batch.probability (b : Batch d j s ρ l k) (h : Projected d j s ρ) (ζ : ℝ) :
    ballProbability d s j ζ ρ =
      mean b.ensemble.data.mass (fun i => chance (b.label i) (Good d s j ζ)) := by
  classical
  let g := fun X => if Good d s j ζ X then (1:ℝ) else 0
  have hc : Fintype.card (Sites d s) = torusSites d s.L := by simp [Sites,Site,torusSites]
  have hs : LinearMap.range ρ ≤ projectedSpace (Sites d s) ⊓
      electronSector (Sites d s × Fin 2) (Fintype.card (Sites d s) - j) := by
    rw [hc]; exact h.2.2.2
  refine Eq.trans (b := ∑ X, g X * holeSetProb ρ X) ?_ ?_
  · rw [hole_sum (d := d) (s := s)]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hn : NoDouble S
    · simp [hn,g]
    simp [hn,basisProb_eq_zero_of_not_mem_range hs (Or.inl hn)]
  simp only [b.exact,chance,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun X _ => ?_
  unfold g
  ring

section Selection

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {p E y Q m L : ∀ n, ι n → ℝ} {a ζ : ℝ}

/-- Select an outcome with large failure probability and asymptotically
minimal energy. The multiplier grows slowly enough to preserve the mean. -/
lemma select_failure (h : Budget p E a) (hl : Lower E a)
    (hy : ∀ n i, y n i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ n, ζ ≤ mean (p n) (y n)) :
    ∃ i : ∀ n, ι n, Tendsto (fun n => E n (i n)) atTop (𝓝 a) ∧
      ∀ δ < ζ, ∀ᶠ n in atTop, δ < y n (i n) := by
  obtain ⟨u,hmin,hu⟩ := h.minima
  have hm := energy_close h hl u hu
  obtain ⟨z,hz,hup⟩ := h.upper
  have hv := (tendsto_of_tendsto_of_tendsto_of_le_of_le hm hz hu hup).sub hm
  rw [sub_self] at hv
  obtain ⟨T,hT,ht,hsmall⟩ := Discrete.gentle_rate (fun n => sub_nonneg.mpr (hu n)) hv
  let score := fun n i => y n i - T n * (E n i - E n (u n))
  choose i _ hi using fun n => Finset.exists_max_image _ (score n) (h.weights n).nonempty
  have he : Tendsto (fun n => E n (i n) - E n (u n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr (hmin n _)) (fun n => ?_) ht
    have hh : 0 ≤ score n (i n) :=
      (show 0 ≤ score n (u n) by simpa [score] using (hy n (u n)).1).trans
        (hi n _ (Finset.mem_univ _))
    rw [← mul_one (T n)⁻¹, le_inv_mul_iff₀ (hT n)]
    exact (sub_nonneg.mp hh).trans (hy n _).2
  refine ⟨i,by simpa using he.add hm,fun δ hd => ?_⟩
  filter_upwards [hsmall.eventually_lt_const (sub_pos.mpr hd)] with n hn
  have hmean := (h.weights n).mean_le (f := score n) fun r => hi n r (Finset.mem_univ _)
  unfold score at hmean
  rw [mean_sub,mean_scale,mean_sub,(h.weights n).const] at hmean
  have hn' : T n * (mean (p n) (E n) - E n (u n)) < ζ - δ := hn
  linarith only [hmean,hn',hf n,mul_nonneg (hT n).le (sub_nonneg.mpr (hmin n (i n)))]

lemma select_charged (h : Mixture.Brackets p Q m L a) (hl : CostFloor Q m a)
    (hy : ∀ n i, y n i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ n, ζ ≤ mean (p n) (y n)) :
    ∃ i : ∀ n, ι n, Tendsto (fun n => Q n (i n)) atTop (𝓝 a) ∧
      Tendsto (fun n => m n (i n)) atTop (𝓝 0) ∧
      ∀ δ < ζ, ∀ᶠ n in atTop, δ < y n (i n) := by
  obtain ⟨E,hb,hc⟩ := charge h
  obtain ⟨i,hi,hf'⟩ := select_failure hb (hc.lower h.cost hl) hy hf
  exact ⟨i,(hc.equal h.cost h.loss hl (k := id) i strictMono_id hi).1,
    hc.trace id i a strictMono_id hi,hf'⟩

end Selection

end RoundDrop.Positions
