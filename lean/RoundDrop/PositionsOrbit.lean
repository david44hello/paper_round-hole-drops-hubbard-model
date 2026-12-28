-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsFrame
public import RoundDrop.PositionsScale

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Discrete HubbardRegion.Closure

section Compact
variable {X : Type} [AddCommGroup X] [MeasurableSpace X]
  {D : Geometry d X} {B A : Set X} {H q : ℝ}
  [TopologicalSpace X] [OpensMeasurableSpace X] [MeasurableAdd₂ X]
  [D.vol.IsAddRightInvariant] [SFinite D.vol] [SecondCountableTopology (Lp Spinor 2 D.vol)]

/-- Keep convergence of the actual orbitals through the last step of F's
compactness argument. The confining set is allowed to be specified a priori. -/
lemma frame_limit (hd : Setting D B) (hA : NullMeasurableSet A D.vol) (hv : D.vol A ≠ ⊤)
    {U : ℕ → Fin j → X → Spinor} {s z r : ℕ → ℝ}
    (ho : ∀ n, Selection D B (r n) H (U n) (s n))
    (hr : Tendsto r atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 q))
    (hb : ∀ n, total D (stencil D (U n) (s n)) ≤ z n)
    (hout : Tendsto (fun n => outside D Aᶜ (U n)) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (F : HubbardRegion.Field d X j), StrictMono k ∧ Competitor D F ∧ phase F ⊆ A ∧
      kinetic D F ≤ q ∧ ∀ i, StrongL2 D.vol (fun n => U (k n) i) (F.value i) := by
  obtain ⟨M,hM⟩ := (hz.div_const (alpha d/2)).bddAbove_range
  have hf (n i) := (ho n).values i
  have hi (n i a) : increment D (U n i) (s n) a ≤ max 1 M := by
    have hle := (total_controls (ho n).sq i a).trans
      (div_le_div_of_nonneg_right (hb n) (half_pos (alpha_pos d)).le)
    exact hle.trans ((hM ⟨n,rfl⟩).trans (le_max_right _ _))
  have ht (i) : SmallShifts D.vol (fun n => U n i) :=
    hd.shifts hr fun n => hf n i
  obtain ⟨k,G,hk,hg,hs⟩ := extract hd.add hd.tests (U := U)
    (fun n i => (hf n i).mem) (fun n i => (hf n i).meas)
    (fun n i => ((ho n).unit i).trans_le (le_max_left _ _))
    hd.meas hd.finite (fun n i => (hf n i).off) ht
    (squeeze_length hr (fun n => (ho n).size)) (fun n => (ho n).nonzero) hi
  have hsq (n) := (ho (k n)).sq
  have he := zero_of_outside hsq hg hs (A := Aᶜ) (hout.comp hk.tendsto_atTop)
  obtain ⟨F,hf',hs',hsub⟩ := cut_values hd.tests hg hs hA he
  have hgram := gram_equal hsq hf' hs' fun n => (ho (k n)).orthogonal
  have hrank := rank_one_limit hs' fun n => (ho (k n)).aligned
  obtain ⟨_,_,ha⟩ := hd.atlas
  obtain ⟨_,hu,_⟩ := ha.around 0
  exact ⟨k,F,hk,Ortho.competitor_iff.mpr ⟨⟨hf',hgram,hrank⟩,
    ne_top_of_le_ne_top hv (measure_mono hsub)⟩,hsub,
    total_lower hu.chart hsq hf' hs' (hz.comp hk.tendsto_atTop) (fun n => hb _),
    fun i => (hs' i).1⟩

end Compact

namespace Path

variable (p : Path d j l)

abbrev Basis (n : ℕ) := Frame (p.K n) j

def values (n : ℕ) (F : p.Basis n) (i : Fin j) :=
  scaled d (Trial.rate l (p.t n)) (plocate d l (p.t n).L) (F.f i)

def bill (n : ℕ) (F : p.Basis n) :=
  orbitSum (d := d) (p.K n) (p.c n).coeff F.f (Trial.rate l (p.t n))
    (p.c n).blocks (p.c n).step (fun i => Pi.single i 1)

def diameter (n : ℕ) :=
  (2:ℝ)^(p.c n).blocks * (p.c n).step / Trial.rate l (p.t n)

lemma selection (n : ℕ) (F : p.Basis n) {b H : ℝ}
    (hb : p.bill n F ≤ b) (hH : b / (p.c n).coeff ≤ H) :
    ∃ s : ℝ, Selection (periodic d l) Set.univ (p.diameter n) H (p.values n F) s ∧
      total (periodic d l) (stencil (periodic d l) (p.values n F) s) ≤
        alpha d * (b / (p.c n).coeff) := by
  let : (periodic d l).vol.IsAddRightInvariant := by unfold periodic; dsimp; infer_instance
  let h := mesh_periodic d l (p.t n).L
  obtain ⟨ha,hS,hN⟩ := (p.c n).valid
  obtain ⟨s,hs,hs',hh⟩ := signed_step h (p.valid n) F.family ha.2.le hN hS
  refine ⟨s,⟨fun i => ⟨scaled_mem h (F.family.off i),scaled_meas h (F.family.off i),
    fun _ hx => (hx (Set.mem_univ _)).elim,modulus_scaled h (F.family.off i) hN hS ?_⟩,
    hs,hs',?_,array_lines (p.valid n) F.family _⟩,?_⟩
  · refine le_trans ?_ hH
    rw [le_div_iff₀ ha.1,mul_comm]
    exact (family_averaged h F.family ⟨ha.1.le,ha.2.le.trans (alpha_le_one d)⟩
      (p.c n).blocks (p.c n).step i).trans hb
  · ext i k
    rw [Matrix.one_apply]
    exact scaled_gram h F.family i k
  have hle := hh.trans hb
  rw [div_mul_eq_mul_div,div_le_iff₀ (alpha_pos d)] at hle
  rw [← mul_div_assoc,le_div_iff₀ ha.1,mul_comm _ (p.c n).coeff,mul_comm (alpha d)]
  exact hle

lemma bill_nonneg (n : ℕ) (F : p.Basis n) : 0 ≤ p.bill n F :=
  orbitSum_nonneg ⟨(p.c n).valid.1.1.le,(p.c n).valid.1.2.le.trans (alpha_le_one d)⟩ _

lemma periodic_frame {A : Set (Torus d l)}
    (hA : NullMeasurableSet A (periodic d l).vol) (hv : (periodic d l).vol A ≠ ⊤)
    {H q : ℝ} {U : ℕ → Fin j → Torus d l → Spinor} {s z r : ℕ → ℝ}
    (ho : ∀ n, Selection (periodic d l) Set.univ (r n) H (U n) (s n))
    (hr : Tendsto r atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 q))
    (hb : ∀ n, total (periodic d l) (stencil (periodic d l) (U n) (s n)) ≤ z n)
    (hout : Tendsto (fun n => outside (periodic d l) Aᶜ (U n)) atTop (𝓝 0)) :
    ∃ (v : ℕ → ℕ) (G : HubbardRegion.Field d (Torus d l) j), StrictMono v ∧
      Competitor (periodic d l) G ∧ phase G ⊆ A ∧ kinetic (periodic d l) G ≤ q ∧
      ∀ i, StrongL2 (periodic d l).vol (fun n => U (v n) i) (G.value i) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : (periodic d l).vol.IsAddRightInvariant := by unfold periodic; dsimp; infer_instance
  let : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  let : (periodic d l).vol.WeaklyRegular := by
    change (volume : Measure (Torus d l)).WeaklyRegular
    infer_instance
  let : SecondCountableTopology (Lp Spinor 2 (periodic d l).vol) := by
    change SecondCountableTopology (Lp Spinor 2 (volume : Measure (Torus d l)))
    infer_instance
  exact frame_limit (U := U) (s := s) (r := r) (z := z)
    (setting_periodic d l) hA hv ho hr hz hb hout

/-- Compactness of any sequence of these frames for which the kinetic
bill is bounded and the omitted mass tends to zero. -/
lemma basis_compact {k : ℕ → ℕ} (hk : StrictMono k) (F : ∀ n, p.Basis (k n))
    {A : Set (Torus d l)} (hA : NullMeasurableSet A (periodic d l).vol)
    (hv : (periodic d l).vol A ≠ ⊤)
    {z : ℕ → ℝ} {q : ℝ} (hz : Tendsto z atTop (𝓝 q))
    (hb : ∀ n, p.bill (k n) (F n) ≤ z n)
    (hout : Tendsto (fun n => outside (periodic d l) Aᶜ (p.values (k n) (F n))) atTop (𝓝 0)) :
    ∃ (v : ℕ → ℕ) (G : HubbardRegion.Field d (Torus d l) j), StrictMono v ∧
      Competitor (periodic d l) G ∧ phase G ⊆ A ∧ kinetic (periodic d l) G ≤ q ∧
      ∀ i, StrongL2 (periodic d l).vol (fun n => p.values (k (v n)) (F (v n)) i) (G.value i) := by
  have h : Tendsto (fun n => z n / (p.c (k n)).coeff) atTop (𝓝 (q / alpha d)) :=
    hz.div (p.scales.coefficient.comp hk.tendsto_atTop) (alpha_pos d).ne'
  obtain ⟨H,hH⟩ := h.bddAbove_range
  choose s hs ht using fun n => p.selection (k n) (F n) (hb n) (hH ⟨n,rfl⟩)
  have hlim := h.const_mul (alpha d)
  rw [mul_div_cancel₀ _ (alpha_pos d).ne'] at hlim
  exact periodic_frame (U := fun n => p.values (k n) (F n)) (s := s)
    (r := fun n => p.diameter (k n)) (z := fun n => alpha d * (z n / (p.c (k n)).coeff))
    (H := H) hA hv hs
    (p.scales.diameter.comp hk.tendsto_atTop) hlim ht hout

end Path

end RoundDrop.Positions
