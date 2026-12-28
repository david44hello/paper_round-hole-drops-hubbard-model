-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsWindow
public import RoundDrop.BallFamily

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

namespace Window
open HubbardSurface.Sec1 HubbardRegion.Discrete
variable {C w : ℝ} {c y : Space d}

abbrev Shifts (d : Dim) := Fin d.toNat → Fin 7

def shift (s : Sample) (m : Shifts d) : Space d :=
  WithLp.toLp 2 fun i => ((m i).val - (3:ℝ)) * s.L

lemma representative (s : Sample) (z : Space d) :
    ∃ v : Space d, (periodic d (side s)).cover v = (periodic d (side s)).cover z ∧
      ∀ i, |v i| ≤ s.L / 2 := by
  let v : Space d := WithLp.toLp 2 fun i =>
    ((AddCircle.equivIco (side s).val (-((s.L:ℝ)/2))) (z i)).val
  refine ⟨v,?_,fun a => ?_⟩
  · funext a
    change (v a : AddCircle (side s).val) = ↑(z a)
    exact (AddCircle.equivIco (side s).val (-((s.L:ℝ)/2))).left_inv (z a)
  have h : v a ∈ Set.Ico (-((s.L:ℝ)/2)) (-((s.L:ℝ)/2)+s.L) :=
    ((AddCircle.equivIco (side s).val (-((s.L:ℝ)/2))) (z a)).property
  exact abs_le.mpr ⟨h.1,by linarith [h.2]⟩

lemma shift_zero (s : Sample) (m : Shifts d) (i : Fin d.toNat) :
    ((shift s m i : ℝ) : AddCircle (side s).val) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨((m i).val : ℤ) - 3,?_⟩
  rw [zsmul_eq_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  rfl

lemma shift_of_small (s : Sample) (x : Space d)
    (hx : ∀ i, (x i : AddCircle (side s).val) = 0)
    (hb : ∀ i, |x i| ≤ 3*s.L) : ∃ m : Shifts d, shift s m = x := by
  have hl : 0 < (s.L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h (i) : ∃ k : Fin 7, ((k.val:ℝ)-3)*s.L = x i := by
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp (hx i)
    rw [zsmul_eq_mul] at hn
    change (n:ℝ) * (s.L:ℝ) = x i at hn
    have hn' : |(n:ℝ)| ≤ 3 := by
      refine le_of_mul_le_mul_right ?_ hl
      rw [← abs_of_pos hl,← abs_mul,abs_of_pos hl,hn]
      exact hb i
    have hn'' : |n| ≤ 3 := by exact_mod_cast hn'
    rw [abs_le] at hn''
    refine ⟨⟨(n+3).toNat,by omega⟩,?_⟩
    have he : (((n+3).toNat:ℕ):ℝ) - 3 = n := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_add,Int.cast_ofNat]
      ring
    exact (congrArg (fun a : ℝ => a*s.L) he).trans hn
  choose m hm using h
  exact ⟨m,PiLp.ext fun i => hm i⟩

/-- Represent the restriction of every periodic ball to the fixed window
by at most 7^d balls. In the large-radius case the window itself suffices. -/
lemma images (s : Sample) (hw : 0 < w) (hl : w*(2*radius d) ≤ s.L/2)
    (c z : Space d) (t : ℝ) :
    ∃ (v : Shifts d → Space d) (r : ℝ), ∀ x ∈ domain d,
      mapPoint s c w x ∈ torusBall s z t ↔ ∃ i, x ∈ Metric.ball (v i) r := by
  have hL : 0 < (s.L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  by_cases ht : 2*s.L ≤ t
  · refine ⟨fun _ => 0,2*radius d,fun x hx =>
      ⟨fun _ => ⟨fun _ => 0,hx⟩,fun _ => ?_⟩⟩
    obtain ⟨a,ha,hb⟩ := representative s (w • x + c - z)
    refine ⟨a+z,?_,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right]
      have h2 : Real.sqrt d.toNat < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        cases d <;> norm_num [Dim.toNat]
      exact (Trial.coord_size (by positivity) hb).trans_lt
        (by linarith [mul_lt_mul_of_pos_right h2 hL])
    funext i
    have hi : (a i : AddCircle (side s).val) = ↑((w • x + c - z) i) := congrFun ha i
    change (((a+z) i : ℝ) : AddCircle (side s).val) = ↑((w • x + c) i)
    rw [PiLp.add_apply,AddCircle.coe_add,hi,PiLp.sub_apply,AddCircle.coe_sub,sub_add_cancel]
  obtain ⟨a,ha,hb⟩ := representative s (z-c)
  let v := fun i : Shifts d => w⁻¹ • (a + shift s i)
  have hmem (x) (i : Shifts d) :
      x ∈ Metric.ball (v i) (t/w) ↔ ‖w • x - (a + shift s i)‖ < t := by
    rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ hw,mul_comm,← abs_of_pos hw,
      ← Real.norm_eq_abs,← norm_smul,smul_sub]
    simp only [v,smul_inv_smul₀ hw.ne',Real.norm_eq_abs,abs_of_pos hw]
  have he (i) : (a i : AddCircle (side s).val) = ↑(z i) - ↑(c i) := by
    rw [← AddCircle.coe_sub]
    exact congrFun ha i
  refine ⟨v,t/w,fun x hx => ?_⟩
  constructor
  · rintro ⟨u,hu,hu'⟩
    have hdist : ‖u-z‖ < 2*s.L := (show ‖u-z‖ < t by rwa [← dist_eq_norm]).trans
      (lt_of_not_ge ht)
    obtain ⟨m,hm⟩ := shift_of_small s (w • x - a - (u-z)) (by
      intro i
      have hui : (u i : AddCircle (side s).val) = ↑((w • x + c) i) := congrFun hu' i
      simp only [PiLp.sub_apply,AddCircle.coe_sub,he,hui,PiLp.add_apply,AddCircle.coe_add]
      abel) (by
      intro i
      have hg := (PiLp.norm_apply_le (w • x) i).trans
        (show ‖w • x‖ ≤ s.L/2 by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw]
          exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le hw.le).trans hl)
      have hu'' := (PiLp.norm_apply_le (u-z) i).trans_lt hdist
      rw [Real.norm_eq_abs] at hg hu''
      rw [PiLp.sub_apply,PiLp.sub_apply]
      exact (abs_sub _ _).trans (by linarith [(abs_sub ((w • x) i) (a i)),hb i]))
    refine ⟨m,(hmem x m).mpr ?_⟩
    rw [hm,show w • x - (a + (w • x - a - (u-z))) = u-z by abel,← dist_eq_norm]
    exact hu
  rintro ⟨i,hi⟩
  refine ⟨w • x - (a + shift s i) + z,?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact (hmem x i).mp hi
  funext b
  change (↑((w • x - (a + shift s i) + z) b) : AddCircle (side s).val) =
    ↑((w • x + c) b)
  simp only [PiLp.sub_apply,PiLp.add_apply,AddCircle.coe_sub,AddCircle.coe_add,he,shift_zero]
  abel

end Window
end RoundDrop.Positions
