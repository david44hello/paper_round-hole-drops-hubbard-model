-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.FacesFubini
public import RoundDrop.SpliceCountable

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Faces.Packets
open Set Splice
open scoped Classical

variable {d : Dim} {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
  {K J : Space d → Y → Spinor}

variable [SFinite μ] (B : Axes (BandSpace μ))

omit [SFinite μ] in
lemma coeff_map (L : Line) {k : Y → Spinor} (hk : MemLp k 2 μ) (w : BandSpace μ) :
    coefficient w (L ∘ k) = L (coefficient w k) := by
  rw [coefficient,coefficient,← L.integral_comp_comm (coeff_int hk w)]
  simp only [Function.comp_apply,map_smul]

omit [SFinite μ] in
lemma term_int (d : Dim) (L : Line) {k : Y → Spinor} (hk : MemLp k 2 μ) :
    Integrable (fun y => term d L (k y)) μ :=
  ((L.comp_memLp' hk).integrable_norm_pow (p := 2) (by decide)).add
    (((hk.sub (L.comp_memLp' hk)).integrable_norm_pow (p := 2) (by decide)).const_mul _)

omit [SFinite μ] in
lemma term_sum (d : Dim) (L : Line) {k : Y → Spinor} (hk : MemLp k 2 μ) :
    HasSum (fun i => term d L (coefficient (B.vec i) k)) (∫ y, term d L (k y) ∂μ) := by
  let M := ContinuousLinearMap.id ℂ Spinor - L
  have hL := L.comp_memLp' hk
  have hM := M.comp_memLp' hk
  have hs := (spin_sum B hL).add ((spin_sum B hM).mul_left (alpha d))
  simp_rw [coeff_map L hk, coeff_map M hk] at hs
  rw [← integral_const_mul, ← integral_add
    (hL.integrable_norm_pow (p := 2) (by decide))
    ((hM.integrable_norm_pow (p := 2) (by decide)).const_mul (alpha d))] at hs
  exact hs

/-- A continuously indexed family with square integrable values and spatial
derivatives. Each section in the coefficient variable is a Sobolev spinor. -/
structure Family (μ : Measure Y) (K : Space d → Y → Spinor)
    (D : Fin d.toNat → Space d → Y → Spinor) : Prop where
  val : SquareField μ K
  grad : ∀ a, SquareField μ (D a)
  weak : ∀ a, ∀ᵐ y ∂μ, WeakPartial (axis (d := d) a)
    (fun x => K x y) (fun x => D a x y)

namespace Family
variable {D : Fin d.toNat → Space d → Y → Spinor} (h : Family μ K D)

def columns (h : Family μ K D) : Columns d where
  f := column B K
  g a := column B (D a)
  val := square B h.val
  grad a := square B (h.grad a)
  h1 i := ⟨(square B h.val).mem i,fun a =>
    ⟨(square B (h.grad a)).mem i,column_weak B h.val (h.grad a) (h.weak a) i⟩⟩

variable (n : Space d → Direction)

theorem response_eq {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    ‖response ((h.columns B).frame n).A v‖^2 =
      ∫ y, ‖∫ x, ⟪K x y,v x⟫_ℂ‖^2 ∂μ :=
  ((h.columns B).test n hv).unique (test_sum B hv h.val)

theorem rho_eq : ((h.columns B).frame n).rho =ᵐ[volume]
    (fun x => ∫ y, ‖K x y‖^2 ∂μ) := by
  filter_upwards [slice h.val,(h.columns B).density n] with x hx he
  exact he.unique (spin_sum B hx)

theorem cost_eq : ∀ᵐ x ∂volume, ∀ P : Line,
    (∑ a, costSq d P (((h.columns B).frame n).D a x)) =
      ∫ y, ∑ a, term d P (D a x y) ∂μ := by
  filter_upwards [ae_all_iff.mpr (fun a => slice (h.grad a)), (h.columns B).kinetic n]
    with x hx he P
  rw [integral_finsetSum _ (fun a _ => term_int d P (hx a))]
  exact (he P).unique (hasSum_sum fun a _ => term_sum B d P (hx a))

end Family

end Faces.Packets
end RoundDrop
