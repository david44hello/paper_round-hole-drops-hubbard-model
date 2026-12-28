-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Core

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces
open Set
open scoped Classical

variable {d : Dim} {s : ℝ}

/-- The first coordinate in the moving frame is the outward normal.
Only spatial variables are transformed. -/
structure Tile (d : Dim) where
  p : Space d
  U : Space d ≃ₗᵢ[ℝ] Space d

namespace Tile
variable (q : Tile d)

def coord (x : Space d) := q.U.symm (x - q.p)
def box (s : ℝ) := q.coord ⁻¹' OptimalBalls.cube d.toNat s
def strip (s : ℝ) :=
  q.box s ∩ {x | q.coord x (firstAxis d) ∈ Ioo (-1 : ℝ) 0}

lemma preserves : MeasurePreserving q.coord volume volume :=
  q.U.symm.measurePreserving.comp (measurePreserving_sub_right volume q.p)

lemma integral (s : ℝ) (g : Space d → ℝ) :
    (∫ x in q.box s, g (q.coord x)) = ∫ y in OptimalBalls.cube d.toNat s, g y := by
  have he : Isometry q.coord := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp [coord, dist_eq_norm, ← map_sub]
  exact q.preserves.setIntegral_preimage_emb he.isClosedEmbedding.measurableEmbedding _ _

lemma measurable_box (s : ℝ) : MeasurableSet (q.box s) := by
  refine q.preserves.measurable ?_
  have eq : OptimalBalls.cube d.toNat s = ⋂ i, {x : Space d | |x i| < s} := by
    ext x
    simp [OptimalBalls.cube]
  rw [eq]
  exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const

lemma measurable_strip (s : ℝ) : MeasurableSet (q.strip s) :=
  (q.measurable_box s).inter
    ((show Measurable (fun x => q.coord x (firstAxis d)) from
      (by unfold coord; fun_prop)) measurableSet_Ioo)

lemma volume_rect (a : Fin d.toNat → Set ℝ) (ha : ∀ i, MeasurableSet (a i)) :
    volume {x | ∀ i, q.coord x i ∈ a i} = ∏ i, volume (a i) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d.toNat)).comp q.preserves
  have eq : {x | ∀ i, q.coord x i ∈ a i} =
      ((MeasurableEquiv.toLp 2 (Fin d.toNat → ℝ)).symm ∘ q.coord) ⁻¹' (univ.pi a) := by
    ext x
    simp only [mem_preimage, Function.comp_apply, mem_univ_pi]
    rfl
  rw [eq, ← Measure.map_apply h.measurable (MeasurableSet.univ_pi ha), h.map_eq, volume_pi_pi]

lemma volume_box (hs : 0 ≤ s) : volume (q.box s) = ENNReal.ofReal ((2*s)^d.toNat) := by
  have eq : q.box s = {x | ∀ i, q.coord x i ∈ Ioo (-s) s} := by
    ext x
    simp [box, OptimalBalls.cube, abs_lt]
  rw [eq, q.volume_rect _ (fun _ => measurableSet_Ioo)]
  simp [Real.volume_Ioo, show s - -s = 2*s by ring, ENNReal.ofReal_pow (by positivity : 0 ≤ 2*s)]

lemma volume_strip (hs : 1 ≤ s) :
    volume (q.strip s) = ENNReal.ofReal ((2*s)^(d.toNat-1)) := by
  let a (i : Fin d.toNat) := if i = firstAxis d then Ioo (-1 : ℝ) 0 else Ioo (-s) s
  have ha (i) : MeasurableSet (a i) := by unfold a; split <;> exact measurableSet_Ioo
  have eq : q.strip s = {x | ∀ i, q.coord x i ∈ a i} := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩ i
      by_cases hi : i = firstAxis d
      · simpa [a,hi] using hx'
      simpa only [a,ite_eq_right hi,mem_Ioo] using abs_lt.mp (hx i)
    · intro hx
      have hf : q.coord x (firstAxis d) ∈ Ioo (-1 : ℝ) 0 := by
        simpa [a] using hx (firstAxis d)
      refine ⟨fun i => abs_lt.mpr ?_, hf⟩
      by_cases hi : i = firstAxis d
      · subst i
        constructor <;> linarith [hf.1,hf.2]
      simpa only [a,ite_eq_right hi,mem_Ioo] using hx i
  have hrest : ∀ i ∈ Finset.univ.erase (firstAxis d), volume (a i) = ENNReal.ofReal (2*s) := by
    intro i hi
    simp [a, Finset.ne_of_mem_erase hi, Real.volume_Ioo, show s - -s = 2*s by ring]
  rw [eq, q.volume_rect a ha,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (firstAxis d)),
    Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 2*s)]
  simp [a, Real.volume_Ioo]

end Tile

variable {ι : Type} [Fintype ι] {q : ι → Tile d} {ψ : Space d → ℝ}

def covered (s : ℝ) (q : ι → Tile d) := ⋃ i, (q i).box s

structure Fits (s : ℝ) (q : ι → Tile d) (ψ : Space d → ℝ) : Prop where
  disjoint : Pairwise fun i j => Disjoint ((q i).box s) ((q j).box s)
  flat : ∀ i, ∀ x ∈ (q i).box s, ψ x = wall ((q i).coord x)

lemma measurable_covered (s : ℝ) (q : ι → Tile d) : MeasurableSet (covered s q) :=
  MeasurableSet.iUnion fun i => (q i).measurable_box s

lemma Fits.sum_integral (h : Fits s q ψ) {f g : Space d → ℝ} (hf : Integrable f volume)
    (he : ∀ i, ∀ᵐ x ∂volume.restrict ((q i).box s), f x = g ((q i).coord x)) :
    (∫ x in covered s q, f x) =
      Fintype.card ι * (∫ x in OptimalBalls.cube d.toNat s, g x) := by
  unfold covered
  rw [integral_iUnion_fintype (fun i => (q i).measurable_box s) h.disjoint
    (fun _ => hf.integrableOn)]
  simp_rw [fun i => (integral_congr_ae (he i)).trans ((q i).integral s g)]
  simp

lemma Fits.volume_covered (h : Fits s q ψ) (hs : 1 ≤ s) :
    volume.real (covered s q) = Fintype.card ι * (2*s)^d.toNat := by
  have h0 : 0 ≤ s := by linarith
  unfold covered
  rw [measureReal_iUnion_fintype h.disjoint (fun i => (q i).measurable_box s)
    (fun i => by rw [(q i).volume_box h0]; exact ENNReal.ofReal_ne_top)]
  simp [measureReal_def, Tile.volume_box _ h0, ENNReal.toReal_ofReal (by positivity :
    0 ≤ (2*s)^d.toNat)]

/-- Every tile contributes its exact cross section to the unit boundary layer. -/
lemma Fits.area_le (h : Fits s q ψ) (hs : 1 ≤ s) {A : Set (Space d)}
    (hA : volume A ≠ ⊤) (hsub : ∀ x, 0 < ψ x → ψ x < 1 → x ∈ A) :
    Fintype.card ι * (2*s)^(d.toNat-1) ≤ volume.real A := by
  have hdis : Pairwise fun i j => Disjoint ((q i).strip s) ((q j).strip s) :=
    fun _ _ hij => (h.disjoint hij).mono inter_subset_left inter_subset_left
  have he : volume.real (⋃ i, (q i).strip s) = Fintype.card ι * (2*s)^(d.toNat-1) := by
    rw [measureReal_iUnion_fintype hdis (fun i => (q i).measurable_strip s)
      (fun i => by rw [(q i).volume_strip hs]; exact ENNReal.ofReal_ne_top)]
    have h0 : 0 ≤ s := by linarith
    simp [measureReal_def, Tile.volume_strip _ hs, ENNReal.toReal_ofReal
      (by positivity : 0 ≤ (2*s)^(d.toNat-1))]
  rw [← he]
  refine measureReal_mono (iUnion_subset fun i x hx => ?_) hA
  have hm := hx.2
  have hψ : ψ x = -((q i).coord x (firstAxis d)) := by
    rw [h.flat i x hx.1, wall, max_eq_left (by linarith [hm.2]), min_eq_right (by linarith [hm.1])]
  exact hsub x (by linarith [hm.2]) (by linarith [hm.1])

end Faces
end RoundDrop
