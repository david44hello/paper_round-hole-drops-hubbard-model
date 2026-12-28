-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsMask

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

variable {a δ b : ℝ}

lemma tilted_zero (ha : a ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ) (v r : Spinor) :
    endpoint 0 a (v+r) ≤ (1+δ)*endpoint 0 a v + (1+δ⁻¹)*‖r‖^2 := by
  have he (w : Spinor) : endpoint 0 a w = a * ‖w‖^2 := by simp [endpoint,act]
  rw [he,he]
  linarith only [mul_le_mul_of_nonneg_left (weighted v r hd) ha.1,
    mul_le_mul_of_nonneg_right ha.2 (by positivity : 0 ≤ (1+δ⁻¹)*‖r‖^2)]

variable (u : Label d j s) (m : Mask (Sites d s)) (hm : 0 < m.mass u.f)

lemma tilted (ha : a ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ)
    (x : Sites d s) (v r : Spinor) :
    endpoint (((masked u m hm).kernel m.kept).P x) a (v+r) ≤
      (1+δ)*endpoint ((u.kernel m.Ω).P x) a v + (1+δ⁻¹)*‖r‖^2 := by
  by_cases hx : x ∈ m.Ω
  · simpa only [masked,Label.kernel,truncate,compressed,hx,ite_true] using
      outer_cut (u.unit x) ha hd v r (x ∈ m.kept)
  have ht : x ∉ m.kept := fun hh => hx (Finset.mem_filter.mp hh).1
  simpa only [Label.kernel,truncate,compressed,ite_eq_right hx,ite_eq_right ht] using
    tilted_zero ha hd v r

lemma edge_scale (P Q : SpinMatrix) (a t : ℝ) (v : Spinor) :
    edge P Q a (t • v) = t^2 * edge P Q a v := by
  rw [edge,edge,endpoint_smul,endpoint_smul]
  ring

lemma contract (P Q : SpinMatrix) (ha : a ∈ Set.Icc (0:ℝ) 1) (v : Spinor)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : edge P Q a (b • v) ≤ edge P Q a v := by
  rw [edge_scale]
  exact mul_le_of_le_one_left ((mul_nonneg ha.1 (sq_nonneg _)).trans (edge_lb _ _ _ ha.2))
    (pow_le_one₀ hb.1 hb.2)

def tailSq (m : Mask (Sites d s)) (v : Sites d s → Spinor) (x : Sites d s) :=
  if x ∈ m.core then 0 else ‖v x‖^2

lemma linear_part (x y : Sites d s) (v : Sites d s → Spinor)
    (he : |m.h y - m.h x| ≤ b) :
    ∃ (t : ℝ) (r : Spinor), t ∈ Set.Icc (0:ℝ) 1 ∧
      m.h y • v y - m.h x • v x = t • (v y - v x) + r ∧
      ‖r‖^2 ≤ b^2 * (tailSq m v x + tailSq m v y) := by
  have hq : (m.h y - m.h x)^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have ht (z) : 0 ≤ tailSq m v z := by unfold tailSq; split <;> positivity
  by_cases hx : x ∈ m.core
  · refine ⟨m.h x,(m.h y - m.h x) • v y,m.range x,by rw [smul_sub,sub_smul]; abel,?_⟩
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    by_cases hy : y ∈ m.core
    · simp [m.full _ hy,m.full _ hx,tailSq,hx,hy]
    exact mul_le_mul hq (le_add_of_nonneg_of_le (ht x) (by simp [tailSq,hy]))
      (sq_nonneg _) (sq_nonneg _)
  refine ⟨m.h y,(m.h y - m.h x) • v x,m.range y,by rw [smul_sub,sub_smul]; abel,?_⟩
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul hq (le_add_of_le_of_nonneg (by simp [tailSq,hx]) (ht y))
    (sq_nonneg _) (sq_nonneg _)

def chain (u : Label d j s) (m : Mask (Sites d s)) (Y : Finset (Sites d s)) :=
  wave u.sg u.f u.χ m.Ω Y

lemma edge_mask (ha : a ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ)
    (x y : Sites d s) (he : |m.h y - m.h x| ≤ b) (Y : Finset (Sites d s)) :
    let v := masked u m hm
    let K := v.kernel m.kept
    let H := u.kernel m.Ω
    let f := chain u m Y
    let g := wave v.sg v.f v.χ m.kept Y
    m.mass u.f * edge (K.P x) (K.P y) a (g y - g x) ≤
      (1+δ) * edge (H.P x) (H.P y) a (f y - f x) +
        (1+δ⁻¹) * (b^2 * (tailSq m f x + tailSq m f y)) := by
  intro v K H f g
  have hv (z) : Real.sqrt (m.mass u.f) • g z = m.tap Y • (m.h z • f z) :=
    m.wave_eq _ _ _ hm _ _
  have hscale := edge_scale (K.P x) (K.P y) a (Real.sqrt (m.mass u.f)) (g y - g x)
  rw [Real.sq_sqrt hm.le,smul_sub,hv,hv,← smul_sub] at hscale
  rw [← hscale]
  refine (contract _ _ ha _ (m.bounds Y)).trans ?_
  obtain ⟨t,r,ht,hr,hs⟩ := linear_part m x y f he
  rw [hr]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (contract (H.P x) (H.P y) ha (f y - f x) ht) (by positivity))
    (mul_le_mul_of_nonneg_left hs (by positivity)))
  unfold edge
  unfold K H v
  linarith only [tilted u m hm ha hd x (t • (f y - f x)) r,
    tilted u m hm ha hd y (t • (f y - f x)) r]

lemma tail_sum (x : Sites d s) :
    (∑ Y, tailSq m (chain u m Y) x) ≤ missed u.sg u.f m.core x := by
  by_cases hx : x ∈ m.core
  · simp [tailSq,missed,hx]
  by_cases hh : x ∈ m.Ω
  · simp [tailSq,missed,hx,chain,wave,hh,norm_smul,u.unit,corr_diag,-Complex.ofReal_pow]
  simpa [tailSq,missed,hx,chain,wave,hh] using site_nonneg u.sg u.f x

lemma bond_mask (ha : a ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ) (x y : Sites d s)
    (he : |m.h y - m.h x| ≤ b) :
    m.mass u.f * bondContribution ((masked u m hm).kernel m.kept) a x y ≤
      (1+δ) * bondContribution (u.kernel m.Ω) a x y +
        (1+δ⁻¹) * (b^2 * (missed u.sg u.f m.core x + missed u.sg u.f m.core y)) := by
  rw [Label.kernel,Label.kernel,(masked u m hm).norm.bond (masked u m hm).unit,
    u.norm.bond u.unit,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun Y _ => edge_mask u m hm ha hd x y he Y)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (tail_sum u m x) (tail_sum u m y))
      (sq_nonneg _)) (by positivity))

end RoundDrop.Positions.Expanding
