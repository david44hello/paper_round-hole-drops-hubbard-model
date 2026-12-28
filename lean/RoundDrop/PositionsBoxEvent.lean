-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsChart
public import RoundDrop.PositionsPull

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
variable {Q : Box d.toNat} {hL : s.L ≤ t.L} {z : Sites d t}

/-- Success in an open box, before the anchor is forgotten. -/
def BoxOK (d : Dim) (j : ℕ) (ζ W R : ℝ) (Q : Box d.toNat) (X : Finset ↥Q.sites) :=
  NearBox Q R W X ∧ ∀ x ∈ X, Pattern d j ζ W R (X.image fun y => y.val - x.val)

def ok (d : Dim) (j : ℕ) (ζ W : ℝ) (t : Sample) (Q : Box d.toNat)
    (X : Finset (Sites d t)) := BoxOK d j ζ W (t.R d) Q (readBox t Q X)

lemma unambiguous {L : ℕ} [NeZero L] {a b : ℤ} (h : (a : ZMod L) = ↑b)
    (hb : |(a:ℝ) - (b:ℝ)| < L) : a = b := by
  have hh : (L:ℤ) ∣ a-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,sub_self]
  have hv : |a-b| < (L:ℤ) := by exact_mod_cast hb
  rw [abs_lt] at hv
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega))

lemma box_diff (hQ : boxSides d Q M (t.R d)) (ht : Boxes.TorusAt d M t)
    (hr : 2 ≤ t.R d) (hm : 16*W ≤ M) (hw : 1 ≤ W)
    {x y : ↥Q.sites} {v : Lattice d}
    (hv : ∀ i, |(v i:ℝ)| < W*t.R d / 2)
    (he : wrap d t.L y.val = wrap d t.L x.val + wrap d t.L v) :
    y.val - x.val = v := by
  have hR := t.R_pos d
  have hp : 0 ≤ M * t.R d := mul_nonneg (by linarith) hR.le
  have hm' := mul_le_mul_of_nonneg_right hm hR.le
  have hw' := le_mul_of_one_le_left hR.le hw
  funext i
  apply unambiguous (L := t.L)
  · have hh : (y.val i:ZMod t.L) = (x.val i:ZMod t.L) + (v i:ZMod t.L) := congrFun he i
    rw [Pi.sub_apply,Int.cast_sub,hh,add_sub_cancel_left]
  have hx := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp x.property) i)
  have hy := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp y.property) i)
  have hD : |y.val i - x.val i| ≤ (Q.side i:ℤ) := by rw [abs_le]; omega
  have hd : |((y.val i - x.val i : ℤ):ℝ)| ≤ (Q.side i:ℝ) := by exact_mod_cast hD
  have hs : (Q.side i:ℝ) ≤ 2 * ⌈M*t.R d⌉₊ := by exact_mod_cast (hQ i).2
  rw [Pi.sub_apply]
  exact (abs_sub _ _).trans_lt (by
    linarith only [hd,hs,Nat.ceil_lt_add_one hp,hm',hw',hv i,ht.1,hr])

theorem tile_event (hQ : boxSides d Q M (t.R d)) (ht : Boxes.TorusAt d M t)
    (hr : 2 ≤ t.R d) (hm : 16*W ≤ M) (hw : 1 ≤ W) (hl : 16*W*t.R d ≤ s.L)
    (he : s.R d = t.R d)
    {X : Finset (Sites d s)}
    (hx : ∀ x ∈ X, fade d t z W ((tile d s t hL z).place x) ≠ 0)
    (hsub : X.image (tile d s t hL z).place ⊆ boxImage d t Q)
    (hp : Portable d j ζ W s X) :
    ok d j ζ W t Q (X.image (tile d s t hL z).place) := by
  classical
  let c := tile d s t hL z
  let Y := readBox t Q (X.image c.place)
  have hY (x : ↥Q.sites) (hx' : x ∈ Y) : ∃ a ∈ X, c.place a = wrap d t.L x.val :=
    Finset.mem_image.mp (Finset.mem_filter.mp hx').2
  have hpos := mul_pos (by linarith : 0 < W) (t.R_pos d)
  have hv (a) (ha : a ∈ X) (b) (hb : b ∈ X) (i) :
      |(unwrap s (b-a) i : ℝ)| < W*t.R d / 2 := by
    rw [← he]
    exact (hp.2 a ha).2 b hb i
  have hd (a) (ha : a ∈ X) (b) (hb : b ∈ X) (x y : ↥Q.sites)
      (h1 : c.place a = wrap d t.L x.val) (h2 : c.place b = wrap d t.L y.val) :
      y.val - x.val = unwrap s (b-a) := by
    apply box_diff hQ ht hr hm hw (hv a ha b hb)
    rw [← h1,← h2]
    have hh := tile_translate hw hl (hx a ha) (unwrap s (b-a))
      (fun i => by linarith [hv a ha b hb i])
    rwa [rewrap,add_sub_cancel] at hh
  constructor
  · intro x hx' y hy'
    obtain ⟨a,ha,h1⟩ := hY _ hx'
    obtain ⟨b,hb,h2⟩ := hY _ hy'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩
    have hd' : y.val i - x.val i = unwrap s (b-a) i := congrFun (hd a ha b hb x y h1 h2) i
    rw [hd']
    exact ⟨(abs_lt.mp (hv a ha b hb i)).1.le,(abs_lt.mp (hv a ha b hb i)).2⟩
  intro x hx'
  obtain ⟨a,ha,h1⟩ := hY _ hx'
  have hc : Y.image (fun y => y.val - x.val) = code (d := d) s X a := by
    ext v
    rw [Finset.mem_image,code,Finset.mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨b,hb,h2⟩ := hY _ hy
      exact ⟨b,hb,(hd a ha b hb _ _ h1 h2).symm⟩
    rintro ⟨b,hb,rfl⟩
    have hbc : c.place b ∈ X.image c.place := Finset.mem_image.mpr ⟨b,hb,rfl⟩
    obtain ⟨y,hy,h2⟩ := Finset.mem_image.mp (hsub hbc)
    have h2' : wrap d t.L y = c.place b := h2
    have hy' : (⟨y,hy⟩ : ↥Q.sites) ∈ Y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,show wrap d t.L y ∈ X.image c.place by rwa [h2']⟩
    exact ⟨_,hy',hd a ha b hb _ _ h1 h2'.symm⟩
  change Pattern d j ζ W (t.R d) (Y.image _)
  rw [hc,← he]
  exact (hp.2 a ha).1

end RoundDrop.Positions.Expanding
