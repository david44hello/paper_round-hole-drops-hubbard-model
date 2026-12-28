-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Compression
public import RoundDrop.Dilation
public import RoundDrop.Plateau
public import RoundDrop.LevelGap

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

theorem level_floor (ha : 0 ≤ aCost d) (hv : VolumeShare d) (hs : ScaleInequality d) :
    LevelFloor d := by
  rintro j hj e ⟨F,hf,he⟩ m
  by_cases hm : 1 ≤ m
  · apply (he.2 m hm).2
    rintro _ ⟨G,hg,hset,_,rfl⟩
    have hvol : priceVolume G ≤ priceVolume F :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf.1.2.1 (measure_mono_ae hset)) ha
    rw [← hv j hj F hf]
    have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
    apply kinetic_rescale (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr hm) hd
    intro r hr
    exact (hs m hm G hg r hr).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right hvol (Real.rpow_nonneg hr.le _)))
  · have ht : gammaPower d ≠ 0 := by rw [gammaPower_eq]; exact inv_ne_zero (share_pos d).ne'
    simp [show m = 0 by omega, Real.zero_rpow ht]

theorem plateau_negligible (hk : 0 < kappaConst d) (ha : 0 ≤ aCost d)
    (hα : 0 ≤ alpha d) (hv : VolumeShare d) (hs : ScaleInequality d)
    (hb : SurfaceOrder d) (hl : LevelLimit d) : Multiplicity d := by
  intro ε hε
  let δ := min (ε/3) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨c,hc,ht⟩ := tangent d
  obtain ⟨η,he,hgap⟩ := gap_modulus _ _ _ _ hk (share_pos d) (share_le d) hc hd
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/δ))
  filter_upwards [eventually_ge_atTop 1, hlarge, Metric.tendsto_nhds.mp (bulk_limit hb) η he,
    hl (-1) η he] with j hj hδ hbulk hlim
  intro e heig
  have hpos : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hn : 1 ≤ δ * (j:ℝ) := (div_le_iff₀' hd).mp hδ
  have eq := hlim e heig
  rw [show ((j:ℤ) + (-1)).toNat = j-1 by omega] at eq
  rw [Real.dist_eq] at hbulk
  obtain ⟨F,hf,hf'⟩ := heig
  have hsum : (∑ i ∈ Finset.range j, e i) = share d * energyAt d j := by
    rw [← filled_levels ha hα hj hf hf', hv j hj F hf]
    ring
  have hsmall (i : ℕ) (hi : e i = e (j-1)) :
      |((min i (2*j) : ℕ) : ℝ) / j - 1| < δ := by
    let x := ((min i (2*j) : ℕ) : ℝ) / j
    have hx : 0 ≤ x := by unfold x; positivity
    have hu : x ≤ 2 := by
      unfold x
      rw [div_le_iff₀ hpos]
      exact_mod_cast (min_le_right i (2*j))
    have hz := normalized_gap hj (level_floor ha hv hs) (show e ∈ spectra d j from ⟨F,hf,hf'⟩)
      hsum (m := min i (2*j)) (plateau_affine e hf'.1 j i hj hi)
    exact hgap x _ _ _ hx hu (Real.rpow_nonneg hx _) (power_bound d hx hu) (ht x hx)
      hbulk.le eq hz
  obtain ⟨S,hS,hcard⟩ := plateau_card e j hj δ hd hd1 hn hsmall
  refine ⟨S,hS,hcard.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)⟩
  linarith only [show δ ≤ ε/3 from min_le_left _ _]

end RoundDrop
