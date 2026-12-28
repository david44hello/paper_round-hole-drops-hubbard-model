-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Dirichlet
public import RoundDrop.Geometry
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace RoundDrop.Flat

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface.Sec1
variable {d : Dim}

/-- Counting the states selected by the Dirichlet trial. The count is
squeezed by secant slopes of the Riesz means at the chemical potential. -/
lemma count (hb : Bulk d) (he : Expansion d) (j : ℝ → ℕ)
    (hj : ∀ t : ℝ, 0 < t → ∀ θ : ℝ, 0 < θ →
      Riesz d t (kappaConst d) - 1 - (kappaConst d - θ)*j t ≤ Riesz d t θ) :
    Tendsto (fun t : ℝ => (j t : ℝ)/t^d.toNat) atTop (𝓝 (rhoStarConst d)) := by
  let k := kappaConst d
  have hk : 0 < k := kappaConst_pos d
  have hd : d.toNat ≠ 0 := by cases d <;> decide
  have ht : Tendsto (fun t : ℝ => 1/t^d.toNat) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hd)
  have hh (θ : ℝ) (hθ : 0 < θ) :
      Tendsto (fun t : ℝ => Riesz d t k / t^d.toNat - 1/t^d.toNat - Riesz d t θ / t^d.toNat)
        atTop (𝓝 (lead d k - lead d θ)) := by
    simpa only [sub_zero] using (((he.1 k hk).sub ht).sub (he.1 θ hθ))
  have hm (θ : ℝ) (hθ : 0 < θ) (t : ℝ) (ht : 0 < t) :
      Riesz d t k / t^d.toNat - 1/t^d.toNat - Riesz d t θ / t^d.toNat ≤
        (k-θ)*((j t:ℝ)/t^d.toNat) := by
    rw [← sub_div,← sub_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sub_le_comm.mp (hj t ht θ hθ)) (by positivity)
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hb.2
  refine tendsto_order.mpr ⟨fun b h => ?_, fun b h => ?_⟩
  · have hi : ∀ᶠ θ : ℝ in 𝓝[<] k, θ < k := self_mem_nhdsWithin
    have hj' : ∀ᶠ θ : ℝ in 𝓝[<] k, 0 < θ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hk)
    obtain ⟨θ,hθ,hb',hs⟩ := (hj'.and (hi.and (hl.eventually_const_lt h))).exists
    rw [slope_comm,slope_def_field] at hs
    have hh' := (hh θ hθ).eventually_const_lt ((lt_div_iff₀' (sub_pos.mpr hb')).mp hs)
    filter_upwards [hh',eventually_gt_atTop (0:ℝ)] with t ht' ht
    exact lt_of_mul_lt_mul_left (ht'.trans_le (hm θ hθ t ht)) (sub_pos.mpr hb').le
  · have hi : ∀ᶠ θ : ℝ in 𝓝[>] k, k < θ := self_mem_nhdsWithin
    obtain ⟨θ,hθ,hs⟩ := (hi.and (hr.eventually_lt_const h)).exists
    rw [slope_def_field] at hs
    have ha := (div_lt_iff₀' (sub_pos.mpr hθ)).mp hs
    have hh' := (hh θ (hk.trans hθ)).eventually_const_lt
      (show (k-θ)*b < lead d k - lead d θ by linarith only [ha])
    filter_upwards [hh',eventually_gt_atTop (0:ℝ)] with t ht' ht
    have ha' := ht'.trans_le (hm θ (hk.trans hθ) t ht)
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hθ).le
    linarith only [ha']

end RoundDrop.Flat
