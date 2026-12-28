-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceNormalize
public import HubbardRegion.Smooth.Energy

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Line := Spinor →L[ℂ] Spinor

open scoped Classical

def line (p : Direction) : Line := (Smooth.pauliLin p).toContinuousLinearMap

def costSq (d : Dim) (P : Line) (A : Row E) :=
  sq (P.comp A) + alpha d * sq (A - P.comp A)

def term (d : Dim) (P : Line) (v : Spinor) := ‖P v‖^2 + alpha d * ‖v-P v‖^2

lemma row_terms (d : Dim) (b : Axes E) (P : Line) (A : Row E) :
    HasSum (fun i => term d P (A (b.vec i))) (costSq d P A) :=
  (row_sq b (P.comp A)).add ((row_sq b (A - P.comp A)).mul_left (alpha d))

namespace Frame
variable (F : Frame d E)

def rho (x : Space d) := sq (F.A x)
def occupied := {x | 0 < F.rho x}
def P (x : Space d) : Line := if x ∈ F.occupied then line (F.n x) else 0
def kinetic (x : Space d) := ∑ a, costSq d (F.P x) (F.D a x)

structure Prepared : Prop extends F.Sobolev where
  bounded : ∃ C : ℝ, ∀ᵐ x ∂volume, F.rho x ≤ C
  compact : ∃ R : ℝ, ∀ᵐ x ∂volume, x ∈ F.occupied → ‖x‖ ≤ R
  measurable : AEStronglyMeasurable (F.occupied.indicator F.n) volume
  unit : ∀ᵐ x ∂volume, x ∈ F.occupied → ‖F.n x‖ = 1
  aligned : ∀ᵐ x ∂volume, ∀ c : E, F.P x (F.A x c) = F.A x c

/-- H¹ expansion before any support, spin or contraction hypotheses. -/
structure Expansion (v : Orbitals d) : Prop where
  nonneg : ∀ i, 0 ≤ v.ν i
  h1 : ∀ i, H1 (whole d) (v.G i) (v.grad i)
  gram : ∀ i j, 0 < v.ν i → 0 < v.ν j →
    (∫ x, ⟪v.G i x,v.G j x⟫_ℂ) = if i = j then 1 else 0
  finite : Summable v.traceH1
  density : v.rho =ᵐ[volume] F.rho
  energy : v.kineticAt =ᵐ[volume] F.kinetic
  spin : v.spin = F.n
  resolution : ∀ f : Space d → Spinor, MemLp f 2 volume →
    HasSum (fun i => v.ν i * ‖∫ x, ⟪v.G i x,f x⟫_ℂ‖^2) (‖response F.A f‖^2)

variable {F} {v : Orbitals d}

lemma Expansion.form (h : F.Expansion v) (f : Space d → Spinor) (hf : MemLp f 2 volume) :
    v.gammaForm f = ‖response F.A f‖^2 := (h.resolution f hf).tsum_eq

lemma Expansion.region (h : F.Expansion v) :
    ∀ᵐ x ∂volume, x ∈ v.occupied ↔ x ∈ F.occupied := by
  filter_upwards [h.density] with x hx
  simp [Orbitals.occupied,occupied,hx]

lemma resolution (hf : F.Sobolev) (b : Axes E) (f : Space d → Spinor) (hv : MemLp f 2 volume) :
    HasSum (fun i => (F.spectral b).ν i * ‖∫ x, ⟪(F.spectral b).G i x,f x⟫_ℂ‖^2)
      (‖response F.A f‖^2) := by
  convert b.parseval (response F.A f) using 1
  funext i
  simp only [spectral,inner_smul_left,integral_const_mul,norm_mul,RCLike.norm_conj,
    mul_pow,← mul_assoc,response_pair hf.val hv]
  rcases (F.mass_nn (b.vec i)).eq_or_lt with he|hp
  · have hz : (∫ x, ⟪F.A x (b.vec i), f x⟫_ℂ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [vanish hf (b.vec i)] with x hx
      simp [(hx he.symm).1]
    simp [hz]
  rw [mass_scale hp,one_mul]

lemma density_eq (hf : F.Sobolev) (b : Axes E) :
    (F.spectral b).rho =ᵐ[volume] F.rho := by
  filter_upwards [ae_all_iff.mpr (fun i => vanish hf (b.vec i))] with x hx
  exact (tsum_congr fun i => F.scaled (b.vec i) (F.A x (b.vec i))
    (fun h => (hx i h).1)).trans (row_sq b (F.A x)).tsum_eq

lemma agrees (hf : F.Sobolev) (b : Axes E) :
    ∀ᵐ x ∂volume, ∀ z, (F.spectral b).P x z = F.P x z := by
  filter_upwards [density_eq hf b] with x hx z
  have he : x ∈ (F.spectral b).occupied ↔ x ∈ F.occupied := by
    simp [Orbitals.occupied,occupied,hx]
  unfold Orbitals.P P
  rw [he]
  split <;> rfl

lemma kinetic_eq (hf : F.Sobolev) (b : Axes E) :
    (F.spectral b).kineticAt =ᵐ[volume] F.kinetic := by
  filter_upwards [agrees hf b,ae_all_iff.mpr (fun i => vanish hf (b.vec i))] with x hp hx
  have hs := hasSum_sum (s := Finset.univ) (fun a _ => row_terms d b (F.P x) (F.D a x))
  unfold Orbitals.kineticAt
  refine (tsum_congr ?_).trans hs.tsum_eq
  intro i
  simp only [hp]
  simp only [spectral,Finset.mul_sum,term,map_smul,← smul_sub]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : F.mass (b.vec i) = 0 → F.D a x (b.vec i) = 0 := fun h => (hx i h).2 a
  rw [mul_add,mul_left_comm _ (alpha d),F.scaled _ _ (fun h => by rw [he h,map_zero]),
    F.scaled _ _ (fun h => by rw [he h,map_zero,sub_zero])]

lemma spectral_state (hf : F.Prepared) (hc : F.contractive) (b : Axes E)
    (he : F.Expansion (F.spectral b)) : (F.spectral b).IsState := by
  refine ⟨fun i => ⟨he.nonneg i,mass_le hf.toSobolev hc b i⟩,he.h1,he.gram,he.finite,?_,?_,?_,?_,?_⟩
  · obtain ⟨C,hC⟩ := hf.bounded
    exact ⟨C,he.density.le.trans hC⟩
  · obtain ⟨R,hR⟩ := hf.compact
    refine ⟨R,?_⟩
    filter_upwards [he.region,hR] with x hx h
    exact h ∘ hx.mp
  · refine hf.measurable.congr ?_
    filter_upwards [he.region] with x hx
    rw [Orbitals.magnet,he.spin,Set.indicator_apply,Set.indicator_apply,hx]
  · filter_upwards [he.region,hf.unit] with x hx h
    exact h ∘ hx.mp
  intro i _
  filter_upwards [agrees hf.toSobolev b,hf.aligned] with x hp hx
  rw [hp]
  simp only [spectral,map_smul,hx]

/-- Simultaneous realization of the quadratic form and both local densities. -/
theorem diagonalize [TopologicalSpace.SeparableSpace E] (hf : F.Sobolev) :
    ∃ v : Orbitals d, F.Expansion v ∧ (F.Prepared → F.contractive → v.IsState) := by
  obtain ⟨b,hb⟩ := diagonal_axes _ (covariance_compact hf.val) (covariance_symm hf.val)
  have he : F.Expansion (F.spectral b) :=
    ⟨fun i => F.mass_nn _,spectral_h1 hf b,spectral_gram hf hb,trace_summable hf b,
      density_eq hf b,kinetic_eq hf b,rfl,resolution hf b⟩
  exact ⟨_,he,fun hh hc => spectral_state hh hc b he⟩

end Frame
end RoundDrop.Splice
