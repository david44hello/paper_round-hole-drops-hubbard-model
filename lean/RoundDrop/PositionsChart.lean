-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsCutCost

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

lemma wrap_coord {d : Dim} {s : Sample} (v : Lattice d)
    (h : ∀ i, (v i : ℝ) ∈ Set.Ico (-(s.L:ℝ)/2) (s.L/2)) :
    unwrap s (wrap d s.L v) = v := by
  funext i
  apply windowCoord_intCast
  · exact_mod_cast (show -(s.L:ℝ) ≤ 2*(v i:ℝ) by linarith [(h i).1])
  exact_mod_cast (show 2*(v i:ℝ) < (s.L:ℝ) by linarith [(h i).2])

lemma wrap_small (v : Lattice d) (h : ∀ i, |(v i : ℝ)| < (s.L:ℝ)/2) :
    unwrap s (wrap d s.L v) = v := by
  apply wrap_coord
  intro i
  obtain ⟨h1,h2⟩ := abs_lt.mp (h i)
  exact ⟨by linarith,h2⟩

def tile (d : Dim) (s t : Sample) (hL : s.L ≤ t.L) (z : Sites d t) :
    Relocate.Chart (Sites d s) (Sites d t) where
  place x := send s t 0 z x
  back x := wrap d s.L (unwrap t (x-z))
  inverse x := by
    simp only [send,sub_zero,add_sub_cancel_right]
    have he : unwrap t (wrap d t.L (unwrap s x)) = unwrap s x := by
      apply wrap_coord
      intro i
      have hh := coord_range (x i)
      have hl : (s.L:ℝ) ≤ t.L := by exact_mod_cast hL
      change (windowCoord (x i):ℝ) ∈ _
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    rw [he,rewrap]

def radial (d : Dim) (t : Sample) (z x : Sites d t) :=
  dist (sitePoint d t x) (sitePoint d t z)

lemma site_embed (x : Sites d t) :
    sitePoint d t x = embed (d := d) (s := t) (side t) x := by
  funext a
  change (((x a).val : ℝ) : AddCircle (side t).val) =
    ↑((t.L:ℝ) * (x a).val / t.L)
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]

lemma radial_coord (x z : Sites d t) (i : Fin d.toNat) :
    dist (sitePoint d t x i) (sitePoint d t z i) =
      |((unwrap t (x-z) i):ℝ)| := by
  rw [site_embed,site_embed,Size.circle_distance,show rate (side t) t = 1 from
    div_self (side t).property.ne',inv_one,one_mul]
  exact (Size.signed_size _).symm

lemma radial_le (x z : Sites d t) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, |(unwrap t (x-z) i : ℝ)| ≤ b) : radial d t z x ≤ b := by
  apply (dist_pi_le_iff hb).mpr
  intro i
  rw [radial_coord]
  exact h i

lemma radial_ge (x z : Sites d t) (i : Fin d.toNat) :
    |(unwrap t (x-z) i : ℝ)| ≤ radial d t z x := by
  rw [← radial_coord]
  exact (dist_pi_le_iff (show 0 ≤ radial d t z x from dist_nonneg)).mp le_rfl i

lemma radial_shift (x z : Sites d t) (i : Fin d.toNat) (n : ℕ) :
    |radial d t z (x+n • Pi.single i 1) - radial d t z x| ≤ n := by
  refine (abs_dist_sub_le _ _ _).trans (radial_le _ _ (Nat.cast_nonneg _) fun a => ?_)
  rw [add_sub_cancel_left]
  by_cases h : a = i
  · subst a
    change |(windowCoord ((n • (Pi.single i 1 : Sites d t)) i):ℝ)| ≤ _
    rw [Pi.smul_apply,Pi.single_eq_same,nsmul_one,Size.signed_size]
    exact Nat.cast_le.mpr ((min_le_left _ _).trans ((ZMod.val_natCast _ _).trans_le
      (Nat.mod_le _ _)))
  simp [unwrap,Pi.smul_apply,Pi.single_eq_of_ne h,windowCoord,NeZero.pos t.L]

def fade (d : Dim) (t : Sample) (z : Sites d t) (W : ℝ) (x : Sites d t) :=
  max 0 (min 1 (2*W - radial d t z x / t.R d))

lemma fade_slow (z x : Sites d t) (i : Fin d.toNat) (n : ℕ) :
    |fade d t z W (x+n • Pi.single i 1) - fade d t z W x| ≤ n / t.R d := by
  have hh := div_le_div_of_nonneg_right (radial_shift x z i n) (t.R_pos d).le
  have hp : 0 ≤ (n:ℝ) / t.R d := div_nonneg (Nat.cast_nonneg _) (t.R_pos d).le
  rw [← abs_of_pos (t.R_pos d)] at hh
  rw [← abs_div,abs_of_pos (t.R_pos d),sub_div,abs_le] at hh
  unfold fade
  rw [abs_le]
  constructor <;> grind

lemma fade_small {z x : Sites d t} (hx : fade d t z W x ≠ 0) :
    radial d t z x < 2*W*t.R d := by
  have hh : 0 < fade d t z W x := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hx)
  rw [fade,lt_max_iff,lt_min_iff] at hh
  exact (div_lt_iff₀ (t.R_pos d)).mp (sub_pos.mp ((hh.resolve_left (lt_irrefl _)).2))

variable {z : Sites d t} {hL : s.L ≤ t.L}

lemma tile_back (_hw : 0 < W) (hl : 16*W*t.R d ≤ s.L)
    {x : Sites d t} (hx : fade d t z W x ≠ 0) :
    (tile d s t hL z).place ((tile d s t hL z).back x) = x := by
  have hh := fade_small hx
  have hu : unwrap s (wrap d s.L (unwrap t (x-z))) = unwrap t (x-z) := by
    apply wrap_small
    intro i
    linarith [radial_ge x z i]
  simp only [tile,send,sub_zero,hu,rewrap,sub_add_cancel]

lemma tile_place (hL : s.L ≤ t.L) (z : Sites d t) (x : Sites d s) :
    unwrap t ((tile d s t hL z).place x - z) = unwrap s x := by
  simp only [tile,send,sub_zero,add_sub_cancel_right]
  apply wrap_coord
  intro i
  have hh := coord_range (x i)
  have hl : (s.L:ℝ) ≤ t.L := by exact_mod_cast hL
  change (windowCoord (x i):ℝ) ∈ _
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

lemma tile_translate (_hw : 1 ≤ W) (hl : 16*W*t.R d ≤ s.L)
    {x : Sites d s} (hx : fade d t z W ((tile d s t hL z).place x) ≠ 0)
    (v : Lattice d) (hv : ∀ i, |(v i:ℝ)| ≤ W*t.R d) :
    (tile d s t hL z).place (x + wrap d s.L v) =
      (tile d s t hL z).place x + wrap d t.L v := by
  have hh := fade_small hx
  have hb : unwrap s (x + wrap d s.L v) = unwrap s x + v := by
    conv_lhs => arg 2; lhs; rw [← rewrap x]
    rw [← map_add]
    apply wrap_small
    intro i
    rw [Pi.add_apply,Int.cast_add]
    have h := radial_ge ((tile d s t hL z).place x) z i
    rw [tile_place] at h
    exact (abs_add_le _ _).trans_lt (by
      linarith [hv i,show 0 ≤ radial d t z ((tile d s t hL z).place x) from dist_nonneg])
  simp only [tile,send,sub_zero,hb,map_add]
  abel

lemma tile_matches (hw : 1 ≤ W) (hl : 16*W*t.R d ≤ s.L)
    {K : Kernel (Sites d s)} (hx : ∀ x ∈ K.sites, fade d t z W ((tile d s t hL z).place x) ≠ 0)
    (i : Fin d.toNat) (n : ℕ) (hn : (n:ℝ) ≤ t.R d) :
    Matches (tile d s t hL z) K (n • Pi.single i 1) (n • Pi.single i 1) := by
  let v : Lattice d := Pi.single i n
  have hh (a) : |(v a:ℝ)| ≤ W*t.R d := by
    refine le_trans ?_ (le_mul_of_one_le_left (t.R_pos d).le hw)
    by_cases he : a = i
    · simpa [v,he] using hn
    simpa [v,he] using (t.R_pos d).le
  have he (L : ℕ) [NeZero L] : wrap d L v = n • Pi.single i 1 := by
    ext a
    by_cases h : a = i <;> simp [v,wrap,h,Pi.smul_apply]
  constructor
  · intro x h
    simpa only [he] using tile_translate hw hl (hx x h) v hh
  · intro x h
    simpa only [map_neg,he,sub_eq_add_neg] using tile_translate hw hl (hx x h) (-v)
      (fun a => by simpa using hh a)

end RoundDrop.Positions.Expanding
