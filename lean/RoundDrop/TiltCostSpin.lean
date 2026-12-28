-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.TiltCostLattice
public import RoundDrop.TiltCostEnergy
public import HubbardRegion.Discrete.Integral

@[expose] public section
noncomputable section
namespace RoundDrop.TiltCost

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff
open HubbardSurface.Sec1

variable {d : Dim}

open HubbardRegion.Discrete

variable {R : ℝ} {u : Orbitals d}

/-- Physical displacement corresponding to a lattice translation. -/
def offset (R : ℝ) (y : Site d) : Space d := WithLp.toLp 2 (fun i => (y i : ℝ) / R)

lemma locate_add (hr : 0 < R) (x : Space d) (y : Site d) :
    locate d R (x + offset R y) = locate d R x + y := by
  funext i
  simp only [locate, offset, PiLp.add_apply, Pi.add_apply]
  rw [mul_add,mul_div_cancel₀ _ hr.ne',Int.floor_add_intCast]

lemma locate_short (hr : 1 ≤ R) {z : Space d} (hz : z ∈ box d) :
    short R (locate d R z) := by
  have he : d.toReal = (d.toNat:ℝ) := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  have hR : 0 < R := zero_lt_one.trans_le hr
  calc
    _ ≤ ∑ _ : Fin d.toNat, (2*R)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hle := Int.floor_le (R*z i)
      have hlt := Int.lt_floor_add_one (R*z i)
      obtain ⟨hl,hu⟩ := abs_le.mp (hz i)
      have hb : |(⌊R*z i⌋ : ℝ)| ≤ 2*R := by
        rw [abs_le]
        constructor <;> nlinarith
      simpa only [sq_abs,locate] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = R^2 * (4*d.toReal) := by
      rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,he]
      ring

lemma offset_limit {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr' : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0)) (z : Space d) :
    Tendsto (fun n => offset (r n) (locate d (r n) z)) atTop (𝓝 z) := by
  have h : Tendsto (fun n i => (locate d (r n) z i : ℝ) / r n)
      atTop (𝓝 (WithLp.ofLp z)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => z i - (r n)⁻¹) atTop (𝓝 (z i)) by
        simpa using (tendsto_const_nhds (x := z i)).sub hr')
      tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · change z i - (r n)⁻¹ ≤ (⌊r n*z i⌋ : ℝ) / r n
      rw [le_div_iff₀ (hr n),sub_mul,inv_mul_cancel₀ (hr n).ne']
      linarith only [Int.lt_floor_add_one (r n * z i)]
    · change (⌊r n*z i⌋ : ℝ) / r n ≤ z i
      rw [div_le_iff₀ (hr n),mul_comm]
      exact Int.floor_le _
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d.toNat => ℝ)).tendsto _).comp h

abbrev SpinL2 (d : Dim) := Lp Direction 2 (volume : Measure (Space d))

lemma square {f : Space d → Direction} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

def move (z : Space d) (f : SpinL2 d) : SpinL2 d :=
  Lp.compMeasurePreserving (fun x => x + z) (measurePreserving_add_right volume z) f

lemma move_square {f : Space d → Direction} (hf : MemLp f 2 volume) (z : Space d) :
    ‖move z (hf.toLp f) - hf.toLp f‖^2 = ∫ x, ‖f (x+z) - f x‖^2 := by
  have hm := measurePreserving_add_right (volume : Measure (Space d)) z
  have he : move z (hf.toLp f) = (hf.comp_measurePreserving hm).toLp _ := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ hm).trans
      ((hm.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
        (hf.comp_measurePreserving hm).coeFn_toLp.symm)
  rw [he, ← MemLp.toLp_sub, square]
  rfl

lemma move_limit {f : ℕ → SpinL2 d} {g : SpinL2 d} {z : ℕ → Space d} {w : Space d}
    (hf : Tendsto f atTop (𝓝 g)) (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => move (z n) (f n)) atTop (𝓝 (move w g)) := by
  let T : Space d → C(Space d, Space d) := fun t => ⟨fun x => x+t,continuous_id.add continuous_const⟩
  have hc : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.add continuous_fst)
  exact hf.compMeasurePreservingLp ((hc.tendsto _).comp hz)
    (fun n => measurePreserving_add_right volume (z n))
    (measurePreserving_add_right volume w) (by norm_num)

lemma magnet_square (hu : u.IsState) :
    ‖hu.magnet_bound.toLp u.magnet‖^2 = volume.real u.occupied := by
  rw [square]
  calc
    _ = ∫ x, u.occupied.indicator (fun _ => (1:ℝ)) x := by
      apply integral_congr_ae
      filter_upwards [hu.unit] with x hx
      by_cases h : x ∈ u.occupied <;> simp [Orbitals.magnet,h,hx]
    _ = _ := by rw [integral_indicator₀ hu.occ,setIntegral_const,smul_eq_mul,mul_one]

namespace Sample
variable (A : Sample d)

def m (y : Site d) : Direction := WithLp.toLp 2 (magField A.Ω A.χ y)

lemma m_off : Off A.Ω A.m := by
  intro x hx
  ext a
  simp [m,magField,hx]

def spinor (x : Site d) : Spinor := WithLp.toLp 2 (A.χ x)

lemma spinor_norm {x : Site d} (hx : x ∈ A.Ω) : ‖A.spinor x‖ = 1 := by
  have h : ‖A.spinor x‖^2 = 1 := (EuclideanSpace.norm_sq_eq _).trans (A.unit x hx)
  nlinarith [norm_nonneg (A.spinor x)]

lemma m_eq {x : Site d} (hx : x ∈ A.Ω) : A.m x = Pieces.bloch (A.spinor x) := by
  ext i
  fin_cases i <;>
    simp [m,magField,hx,blochVec,pauli,dotProduct,Matrix.mulVec,
      Fin.sum_univ_two,Pieces.bloch,spinor,Complex.sq_norm,Complex.normSq_apply] <;> ring

lemma m_unit {x : Site d} (hx : x ∈ A.Ω) : ‖A.m x‖ = 1 := by
  rw [A.m_eq hx, Pieces.bloch_norm _ (A.spinor_norm hx)]

/-- Constant interpolation on half-open mesh cubes. -/
def field (hr : 0 < R) : SpinL2 d :=
  ((mesh_whole d hr).mem A.m_off 2).toLp _

lemma field_square (hr : 0 < R) : ‖A.field hr‖^2 = A.vol R := by
  have ho : Off A.Ω (fun x => ‖A.m x‖^2) := fun x hx => by simp [A.m_off x hx]
  have hs : (∑ x ∈ A.Ω, ‖A.m x‖^2) = A.Ω.card := by
    calc
      _ = ∑ _ ∈ A.Ω, (1:ℝ) := Finset.sum_congr rfl fun x hx => by rw [A.m_unit hx,one_pow]
      _ = _ := by simp
  have hh := (mesh_whole d hr).integral ho
  rw [smul_eq_mul,hs] at hh
  exact (square (show MemLp (fun x => A.m (locate d R x)) 2 volume from
    (mesh_whole d hr).mem A.m_off 2)).trans hh

lemma field_shift (hr : 0 < R) (y : Site d) :
    ‖move (offset R y) (A.field hr) - A.field hr‖^2 = A.shift R y := by
  let g (x : Site d) := ∑ a : Fin 3, (magField A.Ω A.χ (x+y) a - magField A.Ω A.χ x a)^2
  let S := A.Ω ∪ A.Ω.image (fun z => z - y)
  have ho : Off S g := by
    intro x hx
    have hx₁ : x ∉ A.Ω := fun h => hx (Finset.mem_union_left _ h)
    have hx₂ : x + y ∉ A.Ω := fun h =>
      hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+y,h,by simp⟩))
    simp [g,magField,hx₁,hx₂]
  rw [show A.shift R y = (R^d.toNat)⁻¹ * ∑' x, g x from rfl, tsum_eq_sum ho]
  refine (move_square (show MemLp (fun x => A.m (locate d R x)) 2 volume from
    (mesh_whole d hr).mem A.m_off 2) _).trans (Eq.trans ?_ ((mesh_whole d hr).integral ho))
  apply integral_congr_ae
  filter_upwards with x
  rw [locate_add hr,EuclideanSpace.real_norm_sq_eq]
  rfl

end Sample

variable {r : ℕ → ℝ} {A : ℕ → Sample d}

lemma volume_limit (hu : u.IsState) (hr : ∀ n, 0 < r n)
    (hm : Tendsto (fun n => (A n).field (hr n)) atTop (𝓝 (hu.magnet_bound.toLp _))) :
    Tendsto (fun n => (A n).vol (r n)) atTop (𝓝 (volume.real u.occupied)) := by
  rw [← magnet_square hu]
  simpa only [Sample.field_square] using hm.norm.pow 2

/-- Strong convergence of the magnetization alone implies convergence
of all the rounded displacement costs, with no smoothness assumption. -/
lemma shift_limit (hu : u.IsState) (hr : ∀ n, 0 < r n)
    (hr' : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0))
    (hm : Tendsto (fun n => (A n).field (hr n)) atTop (𝓝 (hu.magnet_bound.toLp _)))
    (z : Space d) :
    Tendsto (fun n => (A n).shift (r n) (locate d (r n) z)) atTop (𝓝 (changeSq u z)) := by
  have h := ((move_limit hm (offset_limit hr hr' z)).sub hm).norm.pow 2
  simpa only [Sample.field_shift,move_square,changeSq] using h

end RoundDrop.TiltCost
