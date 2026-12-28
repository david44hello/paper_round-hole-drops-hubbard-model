-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesRim

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set HubbardSurface.Sec1

variable {d : Dim} {s L b : ℝ} {n m : ℕ} {q : Fin n → Tile d}
  {ν : Fin m → Space d} {c : Layer d}

lemma shell_ae [Nonempty (Fin m)] (hu : ∀ k, ‖ν k‖ = 1) (b : ℝ) :
    ∀ᵐ x ∂volume, x ∈ shell ν b → cutoff ν b x < 1 := by
  obtain ⟨U,hU⟩ := frames hu
  have h : ∀ᵐ x ∂volume, ∀ k, (U k).symm x (firstAxis d) ≠ b-1 :=
    ae_all_iff.mpr fun k => coord_ae (U k) _ _
  filter_upwards [h] with x hx
  intro hm
  obtain ⟨k,hk⟩ : ∃ k, b-1 ≤ inner ℝ x (ν k) := by
    by_contra! hn
    exact hm.2 hn
  have he := hx k
  rw [hU k x] at he
  unfold cutoff
  exact lt_of_le_of_lt (min_le_right _ _) (max_lt (by
    linarith [lt_of_le_of_ne hk (Ne.symm he), closest_ge ν x k]) zero_lt_one)

lemma section_iff {q : Tile d} {x : Space d} :
    x ∈ q.strip s ↔ x ∈ q.box s ∧ 0 < wall (q.coord x) ∧ wall (q.coord x) < 1 := by
  simp only [Tile.strip, mem_inter_iff, mem_ofPred_eq, mem_Ioo, wall, lt_min_iff,
    zero_lt_one, true_and, lt_max_iff, lt_self_iff_false, or_false, min_lt_iff,
    false_or, max_lt_iff, and_true, neg_pos]
  constructor <;> rintro ⟨hx,h1,h2⟩ <;> exact ⟨hx, by linarith, by linarith⟩

/-- The grid accounts exactly for the tiled part of the unit shell.
The boundary at depth one has zero volume. -/
lemma section_count [Nonempty (Fin m)] (hu : ∀ k, ‖ν k‖ = 1) (hs : 1 ≤ s)
    (hb : Bornology.IsBounded (body ν b)) (hf : Fits s q (cutoff ν b)) :
    n * (2*s)^(d.toNat-1) + volume.real (shell ν b \ covered s q) =
      volume.real (shell ν b) := by
  have hw := skin hu hb
  have he : shell ν b ∩ covered s q =ᵐ[volume] ⋃ i, (q i).strip s := by
    filter_upwards [shell_ae hu b] with x hx
    simp only [mem_inter_iff, covered, mem_iUnion, section_iff]
    apply propext
    constructor
    · rintro ⟨hm,i,hi⟩
      refine ⟨i,hi,?_⟩
      rw [← hf.flat i x hi]
      exact ⟨(hw.body x).mp hm.1,hx hm⟩
    · rintro ⟨i,hi,h0,h1⟩
      rw [← hf.flat i x hi] at h0 h1
      exact ⟨hw.layer x h0 h1, i, hi⟩
  have hd : Pairwise fun i j => Disjoint ((q i).strip s) ((q j).strip s) :=
    fun _ _ hij => (hf.disjoint hij).mono inter_subset_left inter_subset_left
  have h := measureReal_inter_add_sdiff (measurable_covered s q)
    (hb.subset hw.sub).measure_lt_top.ne (μ := volume)
  rw [measureReal_congr he, measureReal_iUnion_fintype hd (fun i => (q i).measurable_strip s)
    (fun i => by rw [(q i).volume_strip hs]; exact ENNReal.ofReal_ne_top)] at h
  have h0 : 0 ≤ s := by linarith
  simpa only [measureReal_def, Tile.volume_strip _ hs, ENNReal.toReal_ofReal
    (by positivity : 0 ≤ (2*s)^(d.toNat-1)), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using h

private lemma combine {x y z r A B D : ℝ}
    (hx : |x-r*y| ≤ A*D) (hy : |y-z| ≤ B*D) :
    |x-r*z| ≤ (A + |r| * B)*D := by
  rw [show x-r*z = (x-r*y) + r*(y-z) by ring, add_mul, mul_assoc |r|]
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

def massRate (c : Layer d) (s : ℝ) := massShift c s / (2*s)^(d.toNat-1)

/-- Fixed cell and fixed polytope. Both observables have a signed surface
term with an error of edge order. The price estimate does not use a sign
assumption on cell energies. -/
theorem Poly.expansion (P : Poly d) (hg : FiniteGluing d) (hc : c.IsCell s) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∃ u : Orbitals d, u.Trial ∧
      |u.trace - L^d.toNat - massRate c s * (P.surface * L^(d.toNat-1))| ≤ C * L^(d.toNat-2) ∧
      |u.price - c.price s * (P.surface * L^(d.toNat-1))| ≤ C * L^(d.toNat-2) := by
  have _ := P.has_face
  obtain ⟨B,hB,ht⟩ := P.tiling hs
  let D := P.shellError + B
  let M := rhoStarConst d * B + |massRate c s| * D
  let E := (rhoStarConst d + aCost d) * B + |c.price s| * D
  let C := max 1 (max M E)
  have hm : M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have he : E ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [ht, eventually_gt_atTop P.r⁻¹] with L h hL
  obtain ⟨n,q,hf,hrim⟩ := h
  have hp := (inv_pos.mpr P.pos).trans hL
  have hb := bounded_scale hp P.bounded
  have hw := skin P.unit hb
  obtain ⟨u,hu⟩ := hg c s hs hc (Fin n) q _ hw.lip hw.compact hw.range hf
  have hcount := section_count P.unit hs hb hf
  have hsum := P.shell_volume hL
  have harea : |n * (2*s)^(d.toNat-1) - P.surface * L^(d.toNat-1)| ≤ D * L^(d.toNat-2) := by
    have h0 : 0 ≤ volume.real (shell P.ν (L*P.r) \ covered s q) := measureReal_nonneg
    unfold D
    rw [abs_le,add_mul]
    constructor <;> linarith [(abs_le.mp hsum).1, (abs_le.mp hsum).2]
  obtain ⟨htm,hte⟩ := hu.account hc hs hw hf
  rw [P.mass hp, Fintype.card_fin, show n*massShift c s = massRate c s * (n*(2*s)^(d.toNat-1))
    by rw [massRate, mul_left_comm, div_mul_cancel₀ _ (pow_pos (by linarith : 0 < 2*s) _).ne']] at htm
  rw [Fintype.card_fin] at hte
  have hr := rhoStarConst_pos d
  have hρ := htm.trans (mul_le_mul_of_nonneg_left hrim hr.le)
  have ha := hte.trans (mul_le_mul_of_nonneg_left hrim (add_pos hr (exchangeDensity_pos d)).le)
  rw [← mul_assoc _ B] at hρ ha
  exact ⟨u,hu.trial, (combine hρ harea).trans (mul_le_mul_of_nonneg_right hm (pow_pos hp _).le),
    (combine ha harea).trans (mul_le_mul_of_nonneg_right he (pow_pos hp _).le)⟩

end Faces
end RoundDrop
