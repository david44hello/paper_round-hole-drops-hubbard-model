-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Positions

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

attribute [local instance] points_borel law_borel
open HubbardRegion.Discrete

/-- A selected microscopic state with its own measured set. The truncation
is used only to estimate the energy. The law uses the original amplitudes. -/
structure Path (d : Dim) (j : ℕ) (l : Period) where
  t : ℕ → Sample
  u : ∀ n, Label d j (t n)
  Ω : ∀ n, Finset (Sites d (t n))
  c : ∀ n, Cut d ((t n).R d) n
  scale : Scaling d t (𝓝 l.val)
  trace : Tendsto (fun n => particleCount ((u n).kernel (Ω n))) atTop (𝓝 (j:ℝ))
  energy : Tendsto (fun n => scaledFunctional d ((u n).kernel (Ω n)) (c n).coeff
    (Trial.rate l (t n)) (c n).blocks (c n).step (fun i => Pi.single i 1))
      atTop (𝓝 (cost (periodic d l) j))

namespace Path
variable (p : Path d j l)

def law (n : ℕ) : Law d l j := Orbital.pointLaw l (p.u n).norm
def K (n : ℕ) := (p.u n).kernel (p.Ω n)
def success (ζ : ℝ) (n : ℕ) := chance (p.u n) (Good d (p.t n) j ζ)

lemma valid (n : ℕ) : AdmissibleKernel (p.K n) :=
  (p.u n).norm.kernel (p.u n).unit _

lemma marginal (n : ℕ) : Marginal (s := p.t n) (p.K n) (p.law n) :=
  Orbital.law_marginal (p.u n).norm (p.u n).unit l _

lemma scales : Scales d (fun n => Trial.rate l (p.t n)) (fun n => (p.c n).coeff)
    (fun n => (p.c n).blocks) (fun n => (p.c n).step) := by
  have h := cut_scales (fun n => (p.t n).R_pos d) p.c
  refine ⟨h.valid,h.coefficient,h.least,?_⟩
  have hh := p.scale.2.div_const l.val
  rw [div_self l.property.ne'] at hh
  have hlim := h.diameter.div hh one_ne_zero
  rw [zero_div] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Trial.rate,Sample.ratio,Pi.div_apply]
  have := (p.t n).R_pos d
  have := l.property
  have := NeZero.pos (p.t n).L
  field_simp

/-- Simultaneous extraction. The law has a limiting intensity given by the
strong L¹ density limit. Its support is identified with the support of the
very same minimizer as in the convergence in measure of the occupied sets. -/
structure Limit (f : ℕ → ℕ) (P : Law d l j) (T : HubbardRegion.Field d (Torus d l) j)
    (r : Torus d l → ℝ) : Prop where
  mono : StrictMono f
  weak : Tendsto (p.law ∘ f) atTop (𝓝 P)
  component : Component P
  minimum : Minimizes (periodic d l) T
  support : region P = HubbardRegion.support (periodic d l) T
  integrable : Integrable r (periodic d l).vol
  nonneg : ∀ x, 0 ≤ r x
  mass : (∫ x, r x ∂(periodic d l).vol) = (j:ℝ)
  intensity_eq : intensity P = (periodic d l).vol.withDensity (fun x => ENNReal.ofReal (r x))
  phase_eq : {x | 0 < r x} =ᵐ[(periodic d l).vol] phase T
  density_limit : Tendsto (fun n =>
    eLpNorm (pdf (d := d) (s := p.t (f n)) l (p.K (f n)) - r) 1 (periodic d l).vol)
      atTop (𝓝 0)
  cells_limit : Tendsto (fun n => (periodic d l).vol
    (symmDiff (sitesRegion (d := d) (s := p.t (f n)) l (p.K (f n))) (phase T))) atTop (𝓝 0)

theorem compact (hj : 1 ≤ j) : ∃ f P T r, p.Limit f P T r := by
  have hs := p.scales
  have hc := (lemma_5_1 d j).2 l p.t p.scale p.K (fun n => (p.c n).coeff)
    (fun n => (p.c n).step) (fun n => (p.c n).blocks) _ _
    (fun n => ⟨p.valid n,hs.valid n⟩) ⟨alpha_pos d,le_rfl⟩
    hs.coefficient hs.least hs.diameter p.trace p.energy
  obtain ⟨f,r,T,hf,hi,hn,hl,hmass,_,_,_,_,_,_,he⟩ := hc
  obtain ⟨hT,ha,hcells⟩ := he rfl rfl
  obtain ⟨P,g,hg,hP⟩ := CompactSpace.tendsto_subseq (p.law ∘ f)
  have hL : Tendsto (fun n => (p.t n).L) atTop atTop :=
    tendsto_atTop.mpr (side_eventually_large p.scale)
  have hk := (hf.comp hg).tendsto_atTop
  have hI := intensity_limit (t := p.t ∘ (f ∘ g)) (K' := fun n => p.K (f (g n)))
    (P' := p.law ∘ (f ∘ g)) (hL.comp hk) (fun _ => p.valid _) (fun _ => p.marginal _)
    (p.trace.comp hk) (hl.comp hg.tendsto_atTop) hi hn hP
  have hcomp := component hj (Pieces.symmetry_limit (fun n => (p.marginal (f (g n))).1) hP)
    hI hi hn hmass hT ha
  exact ⟨f ∘ g,P,T,r,hf.comp hg,hP,hcomp.1,hT,
    Pieces.identify_support P r hi hn hI _ ha.symm,hi,hn,hmass,hI,ha,
    hl.comp hg.tendsto_atTop,hcells.comp hg.tendsto_atTop⟩

end Path

variable {ζ : ℝ} {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)}

/-- A bad sequence of projected states yields a *single* sequence of labels
of full limiting trace and minimum limiting energy retaining the deficit. -/
theorem select_path (hj : 1 ≤ j) (ht : Scaling d t (𝓝 l.val))
    (hp : ∀ n, Projected d j (t n) (σ n))
    (he : Tendsto (fun n => scaledState d j (t n) (σ n)) atTop (𝓝 (cost (periodic d l) j)))
    (hbad : ∀ n, ballProbability d (t n) j ζ (σ n) < 1-ζ) :
    ∃ p : Path d j l, (∀ δ < ζ, ∀ᶠ n in atTop, p.success ζ n < 1-δ) ∧
      ∃ f : ℕ → ℕ, StrictMono f ∧ p.t = t ∘ f := by
  obtain ⟨E,hE⟩ := he.bddAbove_range
  obtain ⟨f,hf,hb⟩ := choose_increasing _ (batch_exists hj ht hp
    (le_max_left 0 E) (fun n => (hE ⟨n,rfl⟩).trans (le_max_right _ _)))
  let b := fun n => Classical.choice (hb n)
  let B := fun n => (b n).ensemble
  have ht' : Scaling d (t ∘ f) (𝓝 l.val) := ⟨ht.1.comp hf.tendsto_atTop,ht.2.comp hf.tendsto_atTop⟩
  obtain ⟨hs,h⟩ := Joint.sequence_bounds (t := t ∘ f) (σ := fun n => σ (f n)) B ht'
    (he.comp hf.tendsto_atTop)
  have hl := torus_floor (j := j) (K := Joint.kernels B) ht' hs (fun n => (B n).data.admissible)
  let y := fun n i => 1 - chance ((b n).label i) (Good d (t (f n)) j ζ)
  have hy (n i) : y n i ∈ Set.Icc (0:ℝ) 1 := by
    have hc := chance_range ((b n).label i) (Good d (t (f n)) j ζ)
    exact ⟨sub_nonneg.mpr hc.2,sub_le_self _ hc.1⟩
  have hfail (n) : ζ ≤ mean (Joint.weights B n) (y n) := by
    unfold y
    rw [mean_sub,(h.weights n).const]
    exact le_sub_comm.mpr (((b n).probability (hp (f n)) ζ).symm.trans_le (hbad (f n)).le)
  obtain ⟨i,hcost,hm,hd⟩ := select_charged h hl hy hfail
  have hK (n) : Joint.kernels B n (i n) =
      ((b n).label (i n)).kernel ((b n).cells (i n)) := (b n).kernel (i n)
  unfold missing at hm
  unfold torCost at hcost
  simp_rw [hK] at hm hcost
  refine ⟨⟨t ∘ f,fun n => (b n).label (i n),fun n => (b n).cells (i n),
    fun n => (B n).data.cut,ht',missing_limit hm,hcost⟩,fun δ hδ => ?_,f,hf,rfl⟩
  filter_upwards [hd δ hδ] with n hn
  exact lt_sub_comm.mp hn

end RoundDrop.Positions
