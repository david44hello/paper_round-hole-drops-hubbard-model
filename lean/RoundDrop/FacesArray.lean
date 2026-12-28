-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesGlue
public import HubbardRegion.Closed.Lemma

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set
open scoped Classical

variable {d : Dim} {ι : Type} [Fintype ι] {v : ι → Orbitals d} {A : ι → Set (Space d)}

lemma vanishing {u : Orbitals d} (hu : u.IsState) (i : ℕ) (hi : 0 < u.ν i) :
    ∀ᵐ x ∂volume, x ∉ u.occupied → u.G i x = 0 ∧ ∀ b, u.grad i b x = 0 := by
  let F : Tuple d 1 := ⟨fun _ => u.G i, fun _ => u.grad i⟩
  have hF : SobolevTuple (whole d) F := fun _ => hu.h1 i
  have hd (b) : ∀ᵐ x ∂volume, u.G i x = 0 → u.grad i b x = 0 :=
    Closure.chart_zero Closure.chart_whole (hF 0).1 ((hF 0).2 b).1
      (Closure.interior_zero Closure.chart_whole.1
        (Closure.lift_interior Closure.chart_whole hF) 0 b)
  filter_upwards [hu.aligned i hi,ae_all_iff.mpr hd] with x hx hh ho
  have hz : u.G i x = 0 := hx.symm.trans (ite_eq_right ho)
  exact ⟨hz,fun b => hh b hz⟩

structure Separated (v : ι → Orbitals d) (A : ι → Set (Space d)) : Prop where
  state : ∀ i, (v i).IsState
  disj : Pairwise fun i j => Disjoint (A i) (A j)
  off : ∀ i, ∀ᵐ x ∂volume, x ∉ A i → x ∉ (v i).occupied

/-- Relabel the disjoint spectral families on one countable index set. -/
def stack (v : ι → Orbitals d) (e : ℕ ≃ ι × ℕ) : Orbitals d where
  ν k := (v (e k).1).ν (e k).2
  G k := (v (e k).1).G (e k).2
  grad k := (v (e k).1).grad (e k).2
  spin x := ∑ i, (v i).magnet x

namespace Separated
variable (h : Separated v A) (e : ℕ ≃ ι × ℕ)

def clean (v : ι → Orbitals d) (A : ι → Set (Space d)) (x : Space d) :=
  ∀ i, x ∉ A i → x ∉ (v i).occupied ∧
    ∀ k, 0 < (v i).ν k → (v i).G k x = 0 ∧ ∀ b, (v i).grad k b x = 0

include h in
lemma almost_clean : ∀ᵐ x ∂volume, clean v A x := by
  refine ae_all_iff.mpr fun i => ?_
  have hv : ∀ᵐ x ∂volume, ∀ k, 0 < (v i).ν k → x ∉ (v i).occupied →
      (v i).G k x = 0 ∧ ∀ b, (v i).grad k b x = 0 := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hp : 0 < (v i).ν k
    · filter_upwards [vanishing (h.state i) k hp] with x hx _
      exact hx
    exact Eventually.of_forall fun _ hk => (hp hk).elim
  filter_upwards [h.off i,hv] with x ho hx hn
  exact ⟨ho hn, fun k hk => hx k hk (ho hn)⟩

omit [Fintype ι] in
private lemma one_row {f : ι × ℕ → ℝ} {i : ι} (hf : ∀ j, j ≠ i → ∀ n, f (j,n) = 0) :
    (∑' n, f (e n)) = ∑' n, f (i,n) := by
  rw [e.tsum_eq f]
  have hi : Function.Injective (fun k : ℕ => (i,k)) := fun _ _ he => (Prod.mk.inj he).2
  refine (hi.tsum_eq ?_).symm
  rintro ⟨j,k⟩ hk
  by_cases hj : j = i
  · subst j
    exact ⟨k,rfl⟩
  exact (hk (hf j hj k)).elim

private lemma proj_zero (u : Orbitals d) (x : Space d) : u.P x 0 = 0 := by
  simp [Orbitals.P,SpinFrame.pauliProject_zero_right]

include h in
lemma inside {x : Space d} (hx : clean v A x) {i : ι} (hi : x ∈ A i) :
    (stack v e).rho x = (v i).rho x ∧
    (stack v e).P x = (v i).P x ∧
    (x ∈ (stack v e).occupied → (stack v e).spin x = (v i).spin x) ∧
    (stack v e).kineticAt x = (v i).kineticAt x := by
  have hn (j) (hj : j ≠ i) : x ∉ A j :=
    fun hxj => disjoint_left.mp (h.disj hj) hxj hi
  have hr : (stack v e).rho x = (v i).rho x := by
    refine one_row e (f := fun p => (v p.1).ν p.2 * ‖(v p.1).G p.2 x‖^2) (i := i) ?_
    intro j hj k
    rcases ((h.state j).weights k).1.eq_or_lt with hz|hp
    · simp [← hz]
    simp [((hx j (hn j hj)).2 k hp).1]
  have ho : x ∈ (stack v e).occupied ↔ x ∈ (v i).occupied := by
    simp only [Orbitals.occupied,mem_ofPred_eq,hr]
  have hs : x ∈ (stack v e).occupied → (stack v e).spin x = (v i).spin x := by
    intro hocc
    change (∑ j, (v j).magnet x) = _
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem (ho.mp hocc) _
    · exact fun j _ hj => indicator_of_notMem (hx j (hn j hj)).1 _
    · simp
  have he : (stack v e).P x = (v i).P x := by
    funext z
    by_cases hh : x ∈ (stack v e).occupied
    · simp only [Orbitals.P,ite_eq_left hh,ite_eq_left (ho.mp hh),hs hh]
    simp only [Orbitals.P,ite_eq_right hh,ite_eq_right (ho.not.mp hh)]
  refine ⟨hr,he,hs,?_⟩
  simp only [Orbitals.kineticAt,he]
  let f (p : ι × ℕ) := (v p.1).ν p.2 * ∑ b,
    let z := (v p.1).grad p.2 b x
    let w := (v i).P x z
    ‖w‖^2 + alpha d * ‖z-w‖^2
  refine one_row e (f := f) (i := i) ?_
  intro j hj k
  rcases ((h.state j).weights k).1.eq_or_lt with hz|hp
  · simp [f, ← hz]
  simp [f, ((hx j (hn j hj)).2 k hp).2, proj_zero]

include h in
lemma outside {x : Space d} (hx : clean v A x) (ho : ∀ i, x ∉ A i) :
    (stack v e).rho x = 0 ∧ (stack v e).kineticAt x = 0 := by
  constructor
  · unfold Orbitals.rho
    refine Eq.trans (tsum_congr ?_) (show (∑' _ : ℕ, (0:ℝ)) = 0 by simp)
    intro k
    rcases ((h.state (e k).1).weights (e k).2).1.eq_or_lt with hz|hp
    · simp [stack,← hz]
    simp [stack, ((hx _ (ho _)).2 _ hp).1]
  · unfold Orbitals.kineticAt
    refine Eq.trans (tsum_congr ?_) (show (∑' _ : ℕ, (0:ℝ)) = 0 by simp)
    intro k
    rcases ((h.state (e k).1).weights (e k).2).1.eq_or_lt with hz|hp
    · simp [stack,← hz]
    simp [stack, ((hx _ (ho _)).2 _ hp).2, proj_zero]

include h in
private lemma products (p r : ι × ℕ) (hp : 0 < (v p.1).ν p.2) (hr : 0 < (v r.1).ν r.2) :
    (∫ x, ⟪(v p.1).G p.2 x,(v r.1).G r.2 x⟫_ℂ) = if p = r then 1 else 0 := by
  rcases p with ⟨i,k⟩
  rcases r with ⟨j,l⟩
  by_cases hij : i = j
  · subst j
    simpa using (h.state i).gram k l hp hr
  rw [ite_eq_right (by simp [hij])]
  refine Eq.trans (integral_congr_ae ?_) (show (∫ _ : Space d, (0:ℂ)) = 0 by simp)
  filter_upwards [h.almost_clean] with x hx
  by_cases hi : x ∈ A i
  · have hj : x ∉ A j := disjoint_left.mp (h.disj hij) hi
    simp [((hx j hj).2 l hr).1]
  simp [((hx i hi).2 k hp).1]

include h in
lemma active {x : Space d} (hx : clean v A x) (ho : x ∈ (stack v e).occupied) :
    ∃ i, x ∈ (v i).occupied ∧ (stack v e).spin x = (v i).spin x := by
  by_cases ha : ∃ i, x ∈ A i
  · obtain ⟨i,hi⟩ := ha
    refine ⟨i,?_,(h.inside e hx hi).2.2.1 ho⟩
    change 0 < (v i).rho x
    rw [← (h.inside e hx hi).1]
    exact ho
  push Not at ha
  exact ((ne_of_gt (show 0 < (stack v e).rho x from ho)) (h.outside e hx ha).1).elim

include h in
lemma state_stack : (stack v e).IsState := by
  have _ : Nonempty ι := ⟨(e 0).1⟩
  constructor
  · exact fun k => (h.state (e k).1).weights _
  · exact fun k => (h.state (e k).1).h1 _
  · intro k l hk hl
    have he := h.products (e k) (e l) hk hl
    simp only [e.apply_eq_iff_eq] at he
    exact he
  · let f (p : ι × ℕ) := (v p.1).traceH1 p.2
    have hf : 0 ≤ f := fun p => mul_nonneg ((h.state p.1).weights p.2).1
      (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
    have hs : Summable f := (summable_prod_of_nonneg hf).mpr
      ⟨fun i => (h.state i).finite,(hasSum_fintype _).summable⟩
    exact e.summable_iff.mpr hs
  · choose B hB using fun i => (h.state i).bounded
    obtain ⟨j,hj⟩ := Finite.exists_max B
    refine ⟨max (B j) 0,?_⟩
    filter_upwards [h.almost_clean,ae_all_iff.mpr hB] with x hx hb
    by_cases ha : ∃ i, x ∈ A i
    · obtain ⟨i,hi⟩ := ha
      rw [(h.inside e hx hi).1]
      exact ((hb i).trans (hj i)).trans (le_max_left _ _)
    push Not at ha
    rw [(h.outside e hx ha).1]
    exact le_max_right _ _
  · choose B hB using fun i => (h.state i).compact
    obtain ⟨j,hj⟩ := Finite.exists_max B
    refine ⟨B j,?_⟩
    filter_upwards [h.almost_clean,ae_all_iff.mpr hB] with x hx hb ho
    obtain ⟨i,hi,_⟩ := h.active e hx ho
    exact (hb i hi).trans (hj i)
  · have hm : AEStronglyMeasurable (stack v e).spin volume :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ => (h.state i).measurable
    have hρ : AEMeasurable (stack v e).rho volume :=
      AEMeasurable.tsum fun i => aemeasurable_const.mul
        ((show MemLp ((stack v e).G i) 2 volume from
          ((h.state (e i).1).h1 (e i).2).1).aemeasurable.norm.pow_const 2)
    exact hm.indicator₀ (nullMeasurableSet_lt aemeasurable_const hρ)
  · filter_upwards [h.almost_clean, ae_all_iff.mpr (fun i => (h.state i).unit)] with x hx hi ho
    obtain ⟨i,hoi,he⟩ := h.active e hx ho
    rw [he]
    exact hi i hoi
  · intro k hk
    filter_upwards [h.almost_clean, (h.state (e k).1).aligned (e k).2 hk] with x hx ha
    by_cases hi : x ∈ A (e k).1
    · rw [(h.inside e hx hi).2.1]
      exact ha
    have hz : (stack v e).G k x = 0 := ((hx _ hi).2 _ hk).1
    rw [hz,proj_zero]

private lemma coeff_summable {u : Orbitals d} (hu : u.IsState)
    {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    Summable (fun k => u.ν k * ‖∫ x, ⟪u.G k x,f x⟫_ℂ‖^2) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hu.weights k).1 (sq_nonneg _))
    (fun k => ?_) (hu.mass_sum.mul_right (‖hf.toLp f‖^2))
  rcases (hu.weights k).1.eq_or_lt with hz|hp
  · simp [← hz]
  have hk : MemLp (u.G k) 2 volume := (hu.h1 k).1
  let w := hk.toLp (u.G k)
  have he : ⟪w,w⟫_ℂ = 1 := by
    rw [MeasureTheory.L2.inner_def, ← show (∫ x, ⟪u.G k x,u.G k x⟫_ℂ) = 1 by
      simpa using hu.gram k k hp hp]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with x hx
    simp only [w,hx]
  have hn : ‖w‖^2 = 1 := by
    apply Complex.ofReal_injective
    simpa [inner_self_eq_norm_sq_to_K] using he
  have hi : (∫ x, ⟪u.G k x,f x⟫_ℂ) = ⟪w,hf.toLp f⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp,hf.coeFn_toLp] with x hx hy
    simp only [w,hx,hy]
  rw [hi]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq ?_
  rw [mul_pow, hn, one_mul]

include h in
lemma form {f : Space d → Spinor} (hf : MemLp f 2 volume) :
    (stack v e).gammaForm f = ∑ i, (v i).gammaForm f := by
  let F (p : ι × ℕ) := (v p.1).ν p.2 * ‖∫ x, ⟪(v p.1).G p.2 x, f x⟫_ℂ‖^2
  have hs : Summable F :=
    (summable_prod_of_nonneg (f := F) (fun p =>
      mul_nonneg ((h.state p.1).weights p.2).1 (sq_nonneg _))).mpr
      ⟨fun i => coeff_summable (h.state i) hf, (hasSum_fintype _).summable⟩
  change (∑' k, F (e k)) = _
  rw [e.tsum_eq F, hs.tsum_prod,tsum_fintype]
  rfl

end Separated
end Faces
end RoundDrop
