-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsShrink

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.Expanding

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Discrete HubbardRegion.Large HubbardRegion.Orbital
open HubbardSurface.Sec1 HubbardSurface.Sec5
variable {W R M E ε C ζ η : ℝ} {t : Sample}

open Trial Relocate
variable {Q : Box d.toNat} {B : ℕ} {p : Space d}

lemma core_mask (hw : 1 ≤ W) (hm : 16*W ≤ M) (ht : Boxes.TorusAt d M t)
    (u : Label d j t) (Ω : Finset (Sites d t))
    (hc : 0 < captured p W (t.R d) (move (chart d t Q B) (u.kernel Ω))) :
    ∃ (m : Mask (Sites d t)) (z : Sites d t), m.Ω = Ω ∧ m.h = fade d t z W ∧
      particleCount (u.kernel m.core) = captured p W (t.R d) (move (chart d t Q B) (u.kernel Ω)) := by
  classical
  let c := chart d t Q B
  let A := Ω.filter fun x => withinCube p W (t.R d) (c.place x)
  have he : particleCount (u.kernel A) = captured p W (t.R d) (move c (u.kernel Ω)) := by
    rw [captured,show (move c (u.kernel Ω)).sites = Ω.image c.place from rfl,
      Finset.sum_filter,Finset.sum_image c.inverse.injective.injOn]
    change (∑ x ∈ A, ((u.kernel A).Γ x x).trace.re) = _
    have hh : (∑ x ∈ A, ((u.kernel A).Γ x x).trace.re) =
        ∑ x ∈ A, (corr u.sg u.f x x).re :=
      Finset.sum_congr rfl fun x hx => trace_site _ _ u.unit hx
    rw [hh]
    unfold A
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [move_Γ,Label.kernel,trace_site _ _ u.unit hx]
  have hA : A.Nonempty := by
    by_contra hh
    have hz : particleCount (u.kernel A) = 0 := by
      change (∑ x ∈ A, ((u.kernel A).Γ x x).trace.re) = _
      rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]
    exact hc.ne' (he.symm.trans hz)
  obtain ⟨z,hz⟩ := hA
  refine ⟨⟨Ω,A,Finset.filter_subset _ _,fade d t z W,
    fun x => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,?_⟩,z,rfl,rfl,he⟩
  intro x hx
  have hR := t.R_pos d
  have hp := le_mul_of_one_le_left hR.le hw
  have hdist (i) : |((c.place x - c.place z) i : ℝ)| ≤ W*t.R d := by
    have h1 := abs_le.mp ((Finset.mem_filter.mp hx).2 i)
    have h2 := abs_le.mp ((Finset.mem_filter.mp hz).2 i)
    rw [Pi.sub_apply,Int.cast_sub,abs_le]
    field_simp at h1 h2
    constructor <;> linarith
  have hu : unwrap t (x-z) = c.place x - c.place z := by
    have heq : wrap d t.L (c.place x - c.place z) = x-z := by
      ext i
      simp only [wrap,map_sub,Pi.sub_apply,c,chart,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
        Int.cast_natCast,ZMod.natCast_zmod_val]
      abel
    rw [← heq]
    apply wrap_small
    intro i
    linarith [hdist i,ht.1,mul_le_mul_of_nonneg_right hm hR.le]
  have hh : radial d t z x ≤ W*t.R d :=
    radial_le _ _ (by positivity) (by rw [hu]; exact hdist)
  have hlt := (div_le_iff₀ hR).mpr hh
  rw [fade,min_eq_left (by linarith),max_eq_right zero_le_one]

def limitBill (d : Dim) (j : ℕ) (x : ℝ) :=
  ((1+x)*(energyAt d j + x^2) + d.toNat*(2*(x^2+x))) / (1-x^2)

lemma limit_bill (d : Dim) (j : ℕ) :
    Tendsto (fun n => limitBill d j (tol (n+1))) atTop (𝓝 (energyAt d j)) := by
  have h : ContinuousAt (limitBill d j) 0 := by
    unfold limitBill
    fun_prop (disch := norm_num)
  simpa [Function.comp_def,limitBill] using
    h.tendsto.comp (tol_zero.comp (tendsto_add_atTop_nat 1))

/-- A single label with a concentrated core can be tested on the
smaller torus. The error bound is uniform in the size of the original box. -/
lemma one_box (hw : 1 ≤ W) (hm : 16*W ≤ M) (ht : Boxes.TorusAt d M t)
    (hr : 2 ≤ t.R d) (hQ : boxSides d Q M (t.R d))
    (u : Label d j t) (Ω : Finset (Sites d t)) (hsub : Ω ⊆ boxImage d t Q)
    (c : Cut d (t.R d) k) {n : ℕ} (hn : n ≤ k) {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hj : 1 ≤ j) (hval : value u Ω c ≤ energyAt d j + x^2)
    (hc : (j:ℝ) - captured p W (t.R d) (move (chart d t Q B) (u.kernel Ω)) ≤ x^2)
    (ζ : ℝ) :
    ∃ (s : Sample) (v : Label d j s) (A : Finset (Sites d s)) (c' : Cut d (s.R d) n),
      s.R d = t.R d ∧ Boxes.TorusAt d (4*W) s ∧ particleCount (v.kernel A) = j ∧
      value v A c' ≤ limitBill d j x ∧
      chance v (Portable d j ζ W s) ≤ chance u (ok d j ζ W t Q) + x^2 := by
  have hx2 : x^2 < 1 := by nlinarith
  have h1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  obtain ⟨m,z,hΩ,he,hcap⟩ := core_mask (Q := Q) (B := B) (p := p) hw hm ht u Ω (by linarith)
  have hh : remain u m ≤ x^2 := by rw [remain,hcap]; exact hc
  have hmass : 1-x^2 ≤ m.mass u.f := by linarith only [hh,mass_lower u m]
  obtain ⟨s,v,A,c',hR,hT,ha,hb,hp⟩ := shrink hw hm ht hr hQ u m z
    (by rwa [hΩ]) he ((sub_pos.mpr hx2).trans_le hmass) hx c hn ζ
  refine ⟨s,v,A,c',hR,hT,ha,?_,?_⟩
  · rw [hΩ] at hb
    rw [limitBill,le_div_iff₀' (sub_pos.mpr hx2)]
    refine (mul_le_mul_of_nonneg_right hmass (value_nonneg v A c')).trans (hb.trans
      (add_le_add (mul_le_mul_of_nonneg_left hval (by positivity)) ?_))
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ 1 + x⁻¹)).trans_eq ?_
    field_simp
  have ha' := chance_range v (Portable d j ζ W s)
  have hle := (mul_le_mul_of_nonneg_right hmass ha'.1).trans hp
  linarith only [hle,mul_le_mul_of_nonneg_left ha'.2 (sq_nonneg x)]

end RoundDrop.Positions.Expanding
