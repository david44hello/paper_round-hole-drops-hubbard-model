-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsCut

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

variable (u : Label d j s) (m : Mask (Sites d s)) (hm : 0 < m.mass u.f)
variable {a δ : ℝ}

/-- Lipschitz control in lattice coordinates. -/
def SlowMask (d : Dim) (s : Sample) (m : Mask (Sites d s)) : Prop :=
  ∀ (x : Sites d s) (i : Fin d.toNat) (n : ℕ),
    |m.h (x + n • Pi.single i 1) - m.h x| ≤ n / s.R d

lemma shift_mask (ha : a ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ)
    (h : SlowMask d s m) (i : Fin d.toNat) (n : ℕ) :
    m.mass u.f * shiftCost ((masked u m hm).kernel m.kept) a (n • Pi.single i 1) ≤
      (1+δ)*shiftCost (u.kernel m.Ω) a (n • Pi.single i 1) +
        (1+δ⁻¹)*(((n:ℝ)/s.R d)^2 * (2*remain u m)) := by
  unfold shiftCost
  rw [tsum_fintype,tsum_fintype,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    bond_mask u m hm ha hd _ _ (h x i n)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib]
  have he : (∑ x, missed u.sg u.f m.core (x+n • Pi.single i 1)) =
      ∑ x, missed u.sg u.f m.core x :=
    Equiv.sum_comp (Equiv.addRight (n • Pi.single i 1)) _
  rw [he,u.norm.sum_missed u.unit,← two_mul]
  rfl

lemma dir_mask (hd : 0 < δ) (h : SlowMask d s m) (c : Cut d (s.R d) k) (i : Fin d.toNat) :
    let G := fun K : Kernel (Sites d s) => blockAverage c.blocks c.step
      (fun n => shiftCost K c.coeff (n • Pi.single i 1) / (n:ℝ)^2)
    m.mass u.f * G ((masked u m hm).kernel m.kept) ≤
      (1+δ)*G (u.kernel m.Ω) + (1+δ⁻¹)*(2*remain u m)/(s.R d)^2 := by
  intro G
  have h1 := c.valid.2.1
  have h2 := c.valid.2.2
  unfold G
  have ha : c.coeff ∈ Set.Icc (0:ℝ) 1 :=
    ⟨c.valid.1.1.le,c.valid.1.2.le.trans (alpha_le_one d)⟩
  conv_lhs => rw [← add_zero (m.mass u.f * _),← block_affine h2 h1]
  rw [← block_affine h2 h1]
  refine block_mono fun n hn => ?_
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (h1.trans hn.1)
  rw [add_zero,← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (shift_mask u m hm ha hd h i n) (sq_nonneg _)).trans_eq ?_
  have := s.R_pos d
  field_simp

theorem cost_mask (hd : 0 < δ) (h : SlowMask d s m) (c : Cut d (s.R d) k) :
    m.mass u.f * value (masked u m hm) m.kept c ≤
      (1+δ)*value u m.Ω c + d.toNat*((1+δ⁻¹)*(2*remain u m)) := by
  let K := (masked u m hm).kernel m.kept
  let H := u.kernel m.Ω
  let D := fun (K : Kernel (Sites d s)) =>
    differenceForm d K c.coeff c.blocks c.step (fun i => Pi.single i 1)
  have hk : m.mass u.f * D K ≤ (1+δ)*D H +
      (d.toNat:ℝ)*((1+δ⁻¹)*(2*remain u m)/(s.R d)^2) := by
    unfold D differenceForm
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => dir_mask u m hm hd h c i).trans_eq ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  have hR := s.R_pos d
  have hh := mul_le_mul_of_nonneg_left hk (sq_nonneg (s.R d))
  rw [mul_add,mul_left_comm _ (d.toNat:ℝ),mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne')] at hh
  have hv : m.mass u.f * volumeCharge d s m.kept ≤ (1+δ) * volumeCharge d s m.Ω :=
    mul_le_mul ((m.mass_le u.f u.norm).trans (le_add_of_nonneg_right hd.le))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (exchange_pos d).le)
        (pow_nonneg hR.le _)) (volume_nonneg _ _ _) (by positivity)
  change m.mass u.f * ((s.R d)^2 * D K + volumeCharge d s m.kept) ≤
    (1+δ) * ((s.R d)^2 * D H + volumeCharge d s m.Ω) + _
  linarith only [hh,hv]

end RoundDrop.Positions.Expanding
