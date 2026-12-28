-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsBoxEvent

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

open Relocate
variable {Q : Box d.toNat} {δ : ℝ}

lemma chance_mask (u : Label d j t) (m : Mask (Sites d t)) (hm : 0 < m.mass u.f)
    (P : Finset (Sites d t) → Prop) :
    m.mass u.f * chance (masked u m hm) P ≤ chance u P := by
  classical
  unfold chance mean weightsOf
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  dsimp only
  split
  · simp only [masked,mul_one,m.mass_identity _ hm]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (m.bounds X).1 (m.bounds X).2)
  simp

lemma chance_compare (u : Label d j t) (P H : Finset (Sites d t) → Prop)
    (hp : ∀ X, u.f X ≠ 0 → P X → H X) : chance u P ≤ chance u H := by
  classical
  unfold chance mean weightsOf
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hz : u.f X = 0
  · simp [hz]
  by_cases h : P X
  · simp [h,hp X hz h]
  simp only [ite_eq_right h,mul_zero]
  exact mul_nonneg (sq_nonneg _) (by split <;> norm_num)

lemma restrict_cut (c : Cut d (t.R d) k) (h : s.R d = t.R d) {n : ℕ} (hn : n ≤ k) :
    ∃ c' : Cut d (s.R d) n, c'.coeff = c.coeff ∧ c'.blocks = c.blocks ∧ c'.step = c.step := by
  have he : tol k ≤ tol n :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact ⟨⟨c.coeff,c.blocks,c.step,c.valid,c.close.trans he,hn.trans c.least,
    by rw [h]; exact c.diameter.trans he⟩,rfl,rfl,rfl⟩

/-- After multiplying by the cutoff and normalizing, move the whole
label into a fixed-period torus. Neither the kinetic form nor the law
pays a further error for the change of coordinates. -/
theorem shrink (hw : 1 ≤ W) (hm : 16*W ≤ M) (ht : Boxes.TorusAt d M t)
    (hr : 2 ≤ t.R d) (hQ : boxSides d Q M (t.R d))
    (u : Label d j t) (m : Mask (Sites d t)) (z : Sites d t)
    (hsub : m.Ω ⊆ boxImage d t Q) (he : m.h = fade d t z W)
    (hpos : 0 < m.mass u.f) (hd : 0 < δ) (c : Cut d (t.R d) k)
    {n : ℕ} (hn : n ≤ k) (ζ : ℝ) :
    ∃ (s : Sample) (v : Label d j s) (A : Finset (Sites d s)) (c' : Cut d (s.R d) n),
      s.R d = t.R d ∧ Boxes.TorusAt d (4*W) s ∧ particleCount (v.kernel A) = j ∧
      m.mass u.f * value v A c' ≤ (1+δ)*value u m.Ω c +
        d.toNat*((1+δ⁻¹)*(2*remain u m)) ∧
      m.mass u.f * chance v (Portable d j ζ W s) ≤ chance u (ok d j ζ W t Q) := by
  classical
  obtain ⟨s,hs,hT,_⟩ := Boxes.torus_choice d t.positive (by linarith : 1 ≤ 4*W) hr
  have hR : s.R d = t.R d := by rw [Sample.R,hs,Sample.R]
  have hL : s.L ≤ t.L := by
    have hh := hT.2
    rw [hR] at hh
    have h : (s.L:ℝ) ≤ t.L := by
      linarith only [hh,ht.1,mul_le_mul_of_nonneg_right hm (t.R_pos d).le,
        le_mul_of_one_le_left (t.R_pos d).le hw,hr]
    exact_mod_cast h
  have hl : 16*W*t.R d ≤ s.L := by
    have hh := hT.1
    rw [hR] at hh
    linarith only [hh]
  let p := tile d s t hL z
  have hw' : 0 < W := by linarith
  have hx (x) (h : x ∈ m.kept) : fade d t z W x ≠ 0 := by
    rw [← he]; exact (Finset.mem_filter.mp h).2
  have hback (x) (h : x ∈ m.kept) : p.place (p.back x) = x := tile_back hw' hl (hx x h)
  let b := masked u m hpos
  have hb : Carried p b := fun X h x hh => hback _ (m.supported u.f h hh)
  let v := pull p b hb
  let A := m.kept.image p.back
  have hA : A.image p.place = m.kept := by
    unfold A
    rw [Finset.image_image]
    exact (Finset.image_congr hback).trans Finset.image_id
  have hK : move p (v.kernel A) = b.kernel m.kept :=
    (kernel_move p b hb A).trans (congrArg b.kernel hA)
  obtain ⟨c',ha,hN,hS⟩ := restrict_cut c hR hn
  refine ⟨s,v,A,c',hR,hT,?_,?_,?_⟩
  · rw [← move_count p,hK]
    exact masked_full u m hpos
  · have hslow : SlowMask d t m := by
      intro x i r
      rw [he]
      exact fade_slow z x i r
    have hmatch (i : Fin d.toNat) (r : ℕ) (hr' : Valid c.blocks c.step r) :
        Matches p (v.kernel A) (r • Pi.single i 1) (r • Pi.single i 1) := by
      have hr₀ : (r:ℝ) ≤ 2^c.blocks * (c.step:ℝ) := by exact_mod_cast hr'.2.le
      have htol : tol k ≤ 1 := by unfold tol; rw [div_le_iff₀ (by positivity)]; simp
      refine tile_matches hw hl (fun x h => hx _ ?_) i r
        (hr₀.trans ((div_le_one (t.R_pos d)).mp (c.diameter.trans htol)))
      rw [← hA]
      exact Finset.mem_image_of_mem p.place h
    have hval : value v A c' = value b m.kept c := by
      unfold value
      rw [ha,hN,hS,hR,← hK]
      exact (functional (d := d) (e := fun i => Pi.single i 1) (e' := fun i => Pi.single i 1)
        (v.norm.kernel v.unit A) hmatch _ _).symm
    rw [hval]
    exact cost_mask u m hpos hd hslow c
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hpos.le) (chance_mask u m hpos _)
  rw [← chance_pull p b hb]
  refine chance_compare v _ _ fun X hX hport => ?_
  have hh : X.image p.place ⊆ m.kept := m.supported u.f hX
  have hs' : X.image p.place ⊆ boxImage d t Q := hh.trans (Finset.filter_subset _ _ |>.trans hsub)
  exact tile_event hQ ht hr hm hw hl hR
    (fun x h => hx _ (hh (Finset.mem_image_of_mem _ h))) hs' hport

end RoundDrop.Positions.Expanding
