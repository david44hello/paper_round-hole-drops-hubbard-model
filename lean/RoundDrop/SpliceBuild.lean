-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceHilbert
public import RoundDrop.SpliceSea

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open HubbardSurface.Sec1

variable {θ : Cutoff} {Q : Window d} {e : Exterior} {u : Orbitals d} {w : ℝ}
  {G : Frame d Coeff}

lemma gamma_congr {v f : Space d → Spinor} (u : Orbitals d) (h : v =ᵐ[volume] f) :
    u.gammaForm v = u.gammaForm f := by
  apply tsum_congr
  intro i
  have he : (∫ x, ⟪u.G i x,v x⟫_ℂ) = ∫ x, ⟪u.G i x,f x⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
  rw [he]

namespace Plan
variable (P : Plan θ Q e u w)

def assembly (hu : u.IsState) (G : Frame d Coeff) :=
  (P.patch hu).combine G P.n

lemma assembly_sobolev (hw : 1 ≤ w) (hu : u.IsState) (hg : Sea P.b G) :
    (P.assembly hu G).Sobolev := (P.patch_sobolev hw hu).combine hg.sobr _

lemma patch_mass (hu : u.IsState) :
    ∀ᵐ x ∂volume, (P.patch hu).rho x ≤ Q.cut θ w x ^ 2 * u.rho x := by
  filter_upwards [source_rho hu u.spin] with x hx
  let U := (source hu u.spin).cut (Q.cut θ w)
  have he := row_comp_le (P.contraction x) (U.A x)
  rw [one_pow,one_mul] at he
  exact he.trans_eq ((Frame.cut_rho _ _ _).trans (congrArg (Q.cut θ w x ^ 2 * ·) hx))

lemma assembly_mass (hu : u.IsState) (hg : Sea P.b G) :
    ∀ᵐ x ∂volume, (P.assembly hu G).rho x ≤
      Q.cut θ w x ^ 2 * u.rho x + rhoStarConst d * ‖P.b x‖^2 := by
  filter_upwards [P.patch_mass hu,hg.density] with x hx hm
  rw [assembly,Frame.combine_rho,hm]
  exact add_le_add hx le_rfl

lemma assembly_support (hu : u.IsState) (hg : Sea P.b G) :
    ∀ᵐ x ∂volume, x ∈ (P.assembly hu G).occupied →
      (Q.cut θ w x ≠ 0 ∧ x ∈ u.occupied) ∨ P.b x ≠ 0 := by
  filter_upwards [P.assembly_mass hu hg] with x hx he
  change 0 < (P.assembly hu G).rho x at he
  have hp := he.trans_le hx
  by_cases hb : P.b x = 0
  · simp only [hb,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hp
    exact Or.inl ⟨fun h => by simp [h] at hp,pos_of_mul_pos_right hp (sq_nonneg _)⟩
  exact Or.inr hb

lemma ready (hw : 1 ≤ w) (hu : u.IsState) (hg : Sea P.b G) :
    (P.assembly hu G).Prepared := by
  have hs := P.assembly_sobolev hw hu hg
  refine ⟨hs,?_,?_,P.measurable.indicator₀ (Frame.region_meas hs),
    P.normalized.mono (fun x hx _ => hx),Frame.projected hs ?_⟩
  · obtain ⟨B,hB⟩ := hu.bounded
    refine ⟨B+rhoStarConst d,?_⟩
    filter_upwards [P.assembly_mass hu hg,hB] with x hx hb
    exact hx.trans (add_le_add
      ((mul_le_of_le_one_left (hu.density_nonneg x)
        (pow_le_one₀ (cut_range θ Q w x).1 (cut_range θ Q w x).2)).trans hb)
      (mul_le_of_le_one_right (rhoStarConst_pos d).le
        (pow_le_one₀ (norm_nonneg _) (P.envelope_le x))))
  · obtain ⟨R,hR⟩ := hu.compact
    obtain ⟨T,hT⟩ := P.compact.exists_bound_of_continuousOn continuousOn_id
    refine ⟨max R T,?_⟩
    filter_upwards [hR,P.assembly_support hu hg] with x hx he hm
    rcases he hm with h|h
    · exact (hx h.2).trans (le_max_left _ _)
    exact (hT x (subset_tsupport _ h)).trans (le_max_right _ _)
  filter_upwards [P.patch_fixes hu,hg.fixes (fun x => line (P.n x)) P.seaLine] with x hx hy c
  change line (P.n x) ((P.patch hu).A x c.fst + G.A x c.snd) = _
  rw [map_add,hx,hy]
  rfl

lemma form (hw : 1 ≤ w) (hu : u.IsState) (hg : Sea P.b G)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    ‖response (P.assembly hu G).A v‖^2 =
      u.gammaForm (P.pull v) + ‖response G.A v‖^2 :=
  (response_join (P.patch_sobolev hw hu).val hg.sobr.val hv).trans
    (congrArg (· + ‖response G.A v‖^2) (P.patch_form hw hu hv))

lemma allowance (hw : 1 ≤ w) (hu : u.IsState) (hg : Sea P.b G)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    ‖response (P.assembly hu G).A v‖^2 ≤ ∫ x, reserve P.ψ v x := by
  rw [P.form hw hu hg hv]
  have hv' := P.pull_mem hw hv
  refine (add_le_add (gamma_le hu hv') (hg.test _ hv)).trans ?_
  have hi : Integrable (fun x => ‖P.b x‖^2 * ‖v x‖^2) volume := by
    refine (hv.integrable_norm_pow (p := 2) (by decide)).bdd_mul (c := 1)
      (P.lipB.choose_spec.continuous.norm.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (P.envelope_le x)
  have ht := hv'.integrable_norm_pow (p := 2) (by decide)
  rw [← integral_add ht hi]
  refine integral_mono (ht.add hi) (reserve_int P.lip.choose_spec.continuous P.range hv) fun x => ?_
  refine (add_le_add (P.pull_le v x) le_rfl).trans ?_
  rw [reserve,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (P.budget x)) (sq_nonneg _)

lemma inside (hw : 1 ≤ w) (hu : u.IsState) (hg : Sea P.b G)
    (v : Wave d) (hv : ∀ᵐ x ∂volume, Q.depth x ≤ 3*w → v x = 0) :
    ‖response (P.assembly hu G).A v‖^2 = u.gammaForm v := by
  have he : P.pull v =ᵐ[volume] v := by
    filter_upwards [hv] with x hx
    rcases le_or_gt (Q.depth x) (3*w) with h|h
    · simp [pull,hx h]
    simp [pull,cut_one θ hw (show 2*w ≤ Q.depth x by linarith),P.keep x h]
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hz : (∫ x, ‖P.b x‖^2 * ‖v x‖^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hv] with x hx
    rcases le_or_gt (Q.depth x) (3*w) with h|h
    · simp [hx h]
    simp [P.envelope_zero hw (show 2*w ≤ Q.depth x by linarith)]
  have hzero := le_antisymm ((hg.test _ (Lp.memLp v)).trans_eq hz) (sq_nonneg _)
  rw [P.form hw hu hg (Lp.memLp v),hzero,add_zero,gamma_congr u he]

theorem boundary (hw : 1 ≤ w) (hu : u.IsState) (hg : Sea P.b G) :
    (P.assembly hu G).Boundary Q e w u P.p P.ψ := by
  refine ⟨P.ready hw hu hg,P.unit,P.lip,P.range,
    P.same.mono (fun x hx _ => hx),fun _ hv => P.allowance hw hu hg hv,
    ?_,P.inner,P.tail,P.inside hw hu hg⟩
  filter_upwards [P.assembly_support hu hg] with x hx he ho
  rcases hx ho with h|h
  · exact h.1 (cut_zero θ hw (by linarith))
  exact h (P.outer x he)

theorem build (hw : 1 ≤ w) (hu : u.IsState) (hg : Sea P.b G) :
    ∃ c : Layer d, Q.followsWall e w c ∧ Q.retains w u c ∧
      c.energyIn (Q.inside w) = ∫ x in Q.inside w, (P.assembly hu G).price P.ψ x := by
  have := pair_separable
  exact Frame.realize_layer (P.boundary hw hu hg)

end Plan
end RoundDrop.Splice
