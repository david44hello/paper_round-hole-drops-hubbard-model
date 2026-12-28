-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsCompact
public import RoundDrop.PositionsLift

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

variable {ζ δ : ℝ}

/-- The point embedded in F's fixed torus and the original lattice point
are related by the exact mesh scale, including across the seam. -/
lemma site_of_embed {x : Sites d s} {y : Space d} {b : ℝ}
    (hx : embed (d := d) (s := s) l x ∈ (periodic d l).cover '' Metric.ball y b) :
    sitePoint d s x ∈ torusBall s (Trial.rate l s • y) (Trial.rate l s * b) := by
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨Trial.rate l s • z,?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (Trial.rate_pos _ _)]
    exact mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) (Trial.rate_pos _ _)
  funext a
  have hv : (z a : AddCircle l.val) = ↑(l.val * ((x a).val : ℝ) / s.L) := congrFun he a
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff] at hv
  obtain ⟨m,hm⟩ := hv
  rw [zsmul_eq_mul] at hm
  change ((↑(Trial.rate l s * z a)) : AddCircle (side s).val) = ↑((x a).val : ℝ)
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  refine ⟨m,?_⟩
  rw [zsmul_eq_mul]
  change (m : ℝ) * s.L = s.L / l.val * z a - ((x a).val : ℝ)
  have hp := l.property
  have hL : 0 < (s.L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp at hm ⊢
  linarith only [hm]

/-- A site missed by the open target set costs at least one in the sum
of a nonnegative test which is one off that set. -/
lemma missed_le (u : Label d j s) (g : C(Torus d l,ℝ))
    (hg : ∀ x, 0 ≤ g x) (A : Set (Torus d l)) (ho : ∀ x ∉ A, g x = 1) :
    1 - chance u (fun X => X.card = j ∧ ∀ x ∈ X, embed (d := d) (s := s) l x ∈ A) ≤
      testMean (probe j g) (Orbital.pointLaw l u.norm) := by
  classical
  rw [Orbital.mean_identity u.norm _ (Orbital.symmetric_probe j g),chance,mean]
  conv_lhs => lhs; rw [← u.norm.unit]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hX : X.card = j
  · rw [Orbital.site_probe s g X hX]
    by_cases h : ∀ x ∈ X, embed (d := d) (s := s) l x ∈ A
    · rw [ite_eq_left ⟨hX,h⟩,mul_one]
      change ‖u.f X‖ ^ 2 - ‖u.f X‖ ^ 2 ≤ _
      rw [sub_self]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => hg _) (sq_nonneg _)
    rw [ite_eq_right (fun hh => h hh.2),mul_zero,sub_zero]
    push Not at h
    obtain ⟨x,hx,h⟩ := h
    exact le_mul_of_one_le_left (sq_nonneg _) ((ho _ h).symm.trans_le
      (Finset.single_le_sum (fun _ _ => hg _) hx))
  simp [weightsOf,u.norm.holes _ hX]

lemma chance_mono (u : Label d j s) {A B : Finset (Sites d s) → Prop}
    (h : ∀ X, A X → B X) : chance u A ≤ chance u B := by
  exact (weightsOf_sum u).mono fun X => by
    split_ifs with ha hb hb
    · exact le_rfl
    · exact (hb (h _ ha)).elim
    · exact zero_le_one
    · exact le_rfl

namespace Path
variable (p : Path d j l) {f : ℕ → ℕ} {P : Law d l j}
  {T : HubbardRegion.Field d (Torus d l) j} {r : Torus d l → ℝ}

/-- The center from the lifted tuple in original lattice coordinates. -/
def center (y : Space d) (n : ℕ) := Trial.rate l (p.t n) • y

def inside (ζ : ℝ) (y : Space d) (n : ℕ) (X : Finset (Sites d (p.t n))) :=
  X.card = j ∧ ∀ x ∈ X, sitePoint d (p.t n) x ∈ torusBall (p.t n) (p.center y n)
    ((1+ζ) * (stretch d j * radius d * (p.t n).R d))

lemma rates : Tendsto (fun n => Trial.rate l (p.t n) / (p.t n).R d) atTop (𝓝 1) := by
  simp_rw [Trial.rate,div_right_comm _ l.val]
  simpa only [div_self l.property.ne',Sample.ratio] using p.scale.2.div_const l.val

/-- Step 3 for a selected sequence. The conclusion concerns the untruncated
law on lattice hole sets, with the same center as the Euclidean shape bound. -/
theorem containment (h : p.Limit f P T r) {y : Space d} (hj : 1 ≤ j)
    (hρ : 0 < rhoStarConst d) (hd : δ < ζ)
    (hs : region P ⊆ (periodic d l).cover ''
      Metric.ball y ((1+δ) * (stretch d j * radius d))) :
    Tendsto (fun n => chance (p.u (f n)) (p.inside ζ y (f n))) atTop (𝓝 1) := by
  let b := stretch d j * radius d
  let A := (periodic d l).cover '' Metric.ball y ((1+δ)*b)
  have ho : IsOpen A := (Density.flat d l).openMap _ Metric.isOpen_ball
  obtain ⟨g,hg,hg',hr⟩ := exists_continuous_zero_one_of_isClosed
    (show IsClosed (region P) from Measure.isClosed_support) ho.isClosed_compl
    (Set.disjoint_left.mpr fun _ hx hx' => hx' (hs hx))
  have hl := ((test_cont (probe j g)).tendsto P).comp h.weak
  have hz : testMean (probe j g) P = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h.component.2.2.1] with x hx
    change (∑ i, g (x i)) = 0
    exact Finset.sum_eq_zero fun i _ => hg (hx i)
  rw [hz] at hl
  have hb : 0 < b := mul_pos (stretch_pos d hj) (radius_pos hρ)
  have hv := (p.rates.comp h.mono.tendsto_atTop).mul_const (1+δ)
  rw [one_mul] at hv
  have hu := tendsto_const_nhds (x := (1:ℝ)) |>.sub hl
  rw [sub_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => (chance_range _ _).2)
  filter_upwards [hv.eventually_lt_const (show 1+δ < 1+ζ by linarith)] with n hn
  let s := p.t (f n)
  have hn' : Trial.rate l s / s.R d * (1+δ) < 1+ζ := hn
  rw [div_mul_eq_mul_div,div_lt_iff₀ (s.R_pos d)] at hn'
  have hm : Trial.rate l s * ((1+δ)*b) ≤ (1+ζ)*(b*s.R d) := by
    linarith only [mul_lt_mul_of_pos_right hn' hb]
  refine (sub_le_comm.mp (missed_le (p.u (f n)) g (fun x => (hr x).1) A
    (fun _ hx => hg' hx))).trans ?_
  refine chance_mono _ fun X hX => ⟨hX.1,fun x hx => ?_⟩
  exact Set.image_mono (Metric.ball_subset_ball hm) (site_of_embed (s := s) (hX.2 x hx))

end Path

end RoundDrop.Positions
