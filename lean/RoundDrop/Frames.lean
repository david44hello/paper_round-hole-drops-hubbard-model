-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Slow
public import RoundDrop.SpinFramePartition

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open SpinFrame

namespace Texture
variable {d : Dim} {p : Patches d}

def Valid.partitionData (h : Valid p) : SpinPartition d ℕ where
  D := p.D
  isOpen_D := h.domain
  n := p.n
  norm_n := h.unit
  θ := p.θ
  locallyFinite_θ := by
    intro x hx
    obtain ⟨U,hu,S,hs⟩ := h.finite x hx
    refine ⟨U,hu,S.finite_toSet.subset ?_⟩
    rintro k ⟨y,hy,hy'⟩
    by_contra hn
    exact hy' (hs y hy k hn)
  sum_sq_θ := h.partition
  osc_n := fun k _ hx _ hy =>
    h.oscillation k _ ⟨hx.1, subset_closure hx.2⟩ _ ⟨hy.1, subset_closure hy.2⟩

def chosen (p : Patches d) : SpinFrames d :=
  fun i => (patch p i).indicator (partitionSpinor p.D p.n p.θ i)

lemma chosen_eq {x : Space d} {i : ℕ} (hx : x ∈ patch p i) :
    chosen p i x = partitionSpinor p.D p.n p.θ i x :=
  Set.indicator_of_mem hx _

theorem chosen_aligned (h : Valid p) : Aligned p (chosen p) := by
  obtain ⟨K,hK⟩ := h.regular
  have hn (x) (hx : x ∈ p.D) := hK.continuousOn.continuousAt (h.domain.mem_nhds hx)
  intro i
  refine ⟨⟨frameLipNNReal * K,?_⟩, fun _ hx => Set.indicator_of_notMem hx _,?_,?_⟩
  · intro x hx y hy
    rw [chosen_eq hx, chosen_eq hy]
    exact partitionSpinor_lipschitzOnWith h.partitionData hK i hx hy
  · intro x hx
    rw [chosen_eq hx]
    exact ⟨partitionSpinor_norm_on_tsupport h.partitionData i hx (hn x hx.1),
      partitionSpinor_pauliProject_on_tsupport h.partitionData i hx (hn x hx.1)⟩
  · intro x hx y hy hxy
    rw [chosen_eq hx,chosen_eq hy,partitionSpinor_eq_patchSpinor _ _ _ _ hx.1,
      partitionSpinor_eq_patchSpinor _ _ _ _ hy.1]
    exact patchSpinor_eq_of_eq _ _ hxy

theorem chosen_product (p : Patches d) (i : ℕ) (x : Space d) :
    p.θ i x • chosen p i x = p.θ i x • partitionSpinor p.D p.n p.θ i x := by
  by_cases hx : x ∈ p.D
  · by_cases hz : p.θ i x = 0
    · simp [hz]
    rw [chosen_eq (show x ∈ patch p i from ⟨hx, subset_closure (show x ∈ Function.support (p.θ i) from hz)⟩)]
  have ho : x ∉ patch p i := fun h => hx h.1
  simp [chosen, ho, partitionSpinor, hx]

theorem envelope_eq (p : Patches d) (ψ : Space d → ℝ) (i : ℕ) :
    envelope p (chosen p) ψ i = modulatedSpinor p.D p.n p.θ ψ i := by
  funext x
  rw [envelope, modulatedSpinor, mul_smul, chosen_product, mul_smul]

theorem density_eq (h : Valid p) {ψ : Space d → ℝ} (hψ : tsupport ψ ⊆ p.D) (x : Space d) :
    density p (chosen p) ψ x = rhoStarConst d * ψ x ^ 2 := by
  unfold density
  simp_rw [envelope_eq]
  rw [tsum_mul_left]
  exact congrArg (fun t => rhoStarConst d * t) (tsum_modulatedSpinor_norm_sq h.partitionData
    (show Function.support ψ ⊆ p.D from fun _ hx => hψ (subset_closure hx)) x)

end Texture

end RoundDrop
