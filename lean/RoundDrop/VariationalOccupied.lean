-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.VariationalBasis
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variational
open Ortho
open scoped Matrix

variable {d : Dim} {j m : ℕ} {F : Tuple d j} {G : Tuple d m}

/-- A weak equation on the original form domain implies F's equation on
the phase of the selected family, which may be smaller. -/
lemma eigenTuple_of_frame (hf : Admissible (whole d) F) (hg : Frame F G)
    {a : Fin m → ℝ} (he : ∀ i, Eigen (a i) (hg.wave i)) :
    EigenTuple (whole d) G a := by
  intro i g dg h1 hp
  have hproj := (hg.fibres hf.2.2).2
  have hfix : ∀ᵐ x ∂volume, fibreMap F x (g x) = g x := by
    filter_upwards [hp,hproj] with x hx h
    by_cases hx' : x ∈ phase G
    · change project F x (g x) = _
      rw [← h hx',hx]
    have hz : g x = 0 := hx.symm.trans (by simp [project,zero_off_phase G hx'])
    rw [hz,map_zero]
  let w : Wave F := ⟨g,dg,h1,hfix⟩
  have ht := sub_eq_zero.mp (he i w)
  refine Eq.trans ?_ ht
  have hv : Closure.Vanish volume G := Closure.vanish_of_components (D := whole d)
    (fun k b => Closure.chart_zero Closure.chart_whole (hg.sob k).1 ((hg.sob k).2 b).1
      (Closure.interior_zero isOpen_univ (Closure.lift_interior Closure.chart_whole hg.sob) k b))
  rw [← integral_indicator₀ (phase_nullMeasurable hg.sob)]
  apply integral_congr_ae
  filter_upwards [hproj,hv] with x hx hz
  by_cases h : x ∈ phase G
  · rw [Set.indicator_of_mem h]
    simp only [hx h]
    rfl
  rw [Set.indicator_of_notMem h]
  simp [Wave.integrand, Frame.wave, hz h]

lemma optimal_self (hf : Minimizes (whole d) F) (hj : 1 ≤ j) : Optimal F F := by
  have hl := levels_spec hf.1 hj
  have h := filled_levels (Sec1.exchangeDensity_pos d).le (alpha_pos d).le hj hf hl
  have hcost : energyAt d j = kinetic (whole d) F + priceVolume F := hf.2.symm
  rw [hcost,add_sub_cancel_right] at h
  exact ⟨⟨hf.1.1.1,hf.1.1.2.1,fixed_self hf.1.1.2.2⟩,
    h.trans ((hl.2 j hj).unique (infTrace_glb hf.1 hj j))⟩

lemma energies_congr {T : Tuple d j} (hs : phase T = phase F)
    (hp : project T =ᵐ[volume] project F) (m : ℕ) : energiesOn T m = energiesOn F m := by
  ext q
  constructor
  · rintro ⟨G,hg,hle,hproj,rfl⟩
    refine ⟨G,hg,by rwa [← hs],?_,rfl⟩
    filter_upwards [hproj,hp] with x hx he hh
    exact (hx hh).trans he
  · rintro ⟨G,hg,hle,hproj,rfl⟩
    refine ⟨G,hg,by rwa [hs],?_,rfl⟩
    filter_upwards [hproj,hp] with x hx he hh
    exact (hx hh).trans he.symm

end Variational

open Ortho Variational
open scoped Matrix

/-- Diagonalize the occupied orbitals of the given minimizer by a unitary
matrix. This preserves the density pointwise and the projector almost
everywhere. The increasing eigenvalues are the first j variational levels. -/
theorem Levels.occupied_basis {d : Dim} {j : ℕ} {F : Tuple d j} {a : ℕ → ℝ}
    (ha : Levels F a) (hf : Minimizes (whole d) F) (hj : 1 ≤ j) :
    ∃ A : Matrix (Fin j) (Fin j) ℂ, Aᴴ * A = 1 ∧
      let T := corrected A F
      Minimizes (whole d) T ∧ density T = density F ∧ project T =ᵐ[volume] project F ∧
      Levels T a ∧ EigenTuple (whole d) T (fun i => a i.val) := by
  have : NeZero j := ⟨by omega⟩
  have hopt := optimal_self hf hj
  have hc := ((HubbardRegion.lemma_2_5 d j hj).1.2 F hf).1
  obtain ⟨A,hA,ht,he⟩ := ordered_basis hf.1 hj hc hopt
  let T := corrected A F
  have hd : density T = density F := density_rotate hA F
  have hs : phase T = phase F := by simp only [phase,hd]
  obtain ⟨hr,hp⟩ := ht.1.fibres hf.1.1.2.2
  have heq : project T =ᵐ[volume] project F := by
    filter_upwards [hp] with x hx
    by_cases h : x ∈ phase T
    · exact hx h
    have h' : x ∉ phase F := by rwa [← hs]
    funext v
    simp [project,zero_off_phase T h,zero_off_phase F h']
  refine ⟨A,hA,?_,hd,heq,?_,?_⟩
  · have hh : Competitor (whole d) T := ⟨⟨ht.1.sob,ht.1.orth,hr⟩,by rw [hs]; exact hf.1.2.1,
      (integrable_cost ht.1.sob).integrableOn⟩
    refine ⟨hh,?_⟩
    have hk : kinetic (whole d) T = kinetic (whole d) F := ht.2.trans hopt.2.symm
    change energy (whole d) T = _
    rw [energy,hk,hs]
    exact hf.2
  · refine ⟨ha.1,fun m hm => ?_⟩
    change IsGLB (energiesOn T m) _
    rw [energies_congr hs heq]
    exact ha.2 m hm
  · rw [ha.unique (levels_spec hf.1 hj)]
    exact eigenTuple_of_frame hf.1.1 ht.1 he

end RoundDrop
