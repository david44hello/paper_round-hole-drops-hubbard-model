-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceCountable
public import RoundDrop.TiltCostLimit
public import RoundDrop.StateBessel

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

variable {u : Orbitals d}

def amp (u : Orbitals d) (i : ℕ) := (Real.sqrt (u.ν i) : ℂ)

lemma amp_sq (hu : u.IsState) (i : ℕ) : ‖amp u i‖^2 = u.ν i := by
  rw [amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hu.weights i).1]

lemma amp_norm (hu : u.IsState) (i : ℕ) (w : Spinor) :
    ‖amp u i • w‖^2 = u.ν i * ‖w‖^2 := by rw [norm_smul,mul_pow,amp_sq hu]

lemma amp_term (hu : u.IsState) (i : ℕ) (P : Line) (w : Spinor) :
    term d P (amp u i • w) = u.ν i * term d P w := by
  simp only [term,map_smul,← smul_sub,amp_norm hu]
  ring

lemma old_grad_sum (hu : u.IsState) (a : Fin d.toNat) :
    Summable (fun i => u.ν i * ∫ x, ‖u.grad i a x‖^2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hu.weights i).1
    (integral_nonneg (fun _ => sq_nonneg _))) (fun i => ?_) hu.grad_sum
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun b => ∫ x, ‖u.grad i b x‖^2)
    (fun b _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ a)) (hu.weights i).1

def old (hu : u.IsState) : Columns d where
  f i x := amp u i • u.G i x
  g a i x := amp u i • u.grad i a x
  val := by
    refine ⟨fun i => (hu.h1 i).1.const_smul (amp u i),hu.mass_sum.congr fun i => ?_⟩
    simp_rw [amp_norm hu,integral_const_mul]
    rcases (hu.weights i).1.eq_or_lt with h|h
    · simp [← h]
    rw [TiltCost.orbital_mass hu h,mul_one]
  grad a := by
    refine ⟨fun i => ((hu.h1 i).2 a).1.const_smul (amp u i),?_⟩
    simp_rw [amp_norm hu,integral_const_mul]
    exact old_grad_sum hu a
  h1 i := ⟨(hu.h1 i).1.const_smul (amp u i),fun a =>
    ⟨((hu.h1 i).2 a).1.const_smul (amp u i),Ortho.weak_smul ((hu.h1 i).2 a).2 (amp u i)⟩⟩

def source (hu : u.IsState) (n : Space d → Direction) := (old hu).frame n

lemma source_sobolev (hu : u.IsState) (n : Space d → Direction) :
    (source hu n).Sobolev := (old hu).sobolev n

lemma source_rho (hu : u.IsState) (n : Space d → Direction) :
    (source hu n).rho =ᵐ[volume] u.rho := by
  filter_upwards [(old hu).density n] with x hx
  rw [source,← hx.tsum_eq,Orbitals.rho]
  exact tsum_congr fun i => amp_norm hu i _

lemma source_cost (hu : u.IsState) (n : Space d → Direction) :
    ∀ᵐ x ∂volume, ∀ P : Line, (∑ a, costSq d P ((source hu n).D a x)) =
      ∑' i, u.ν i * ∑ a, term d P (u.grad i a x) := by
  filter_upwards [(old hu).kinetic n] with x hx P
  rw [source,← (hx P).tsum_eq]
  exact tsum_congr fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => amp_term hu i P _

lemma source_form (hu : u.IsState) (n : Space d → Direction)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    ‖response (source hu n).A v‖^2 = u.gammaForm v := by
  rw [source,← ((old hu).test n hv).tsum_eq,Orbitals.gammaForm]
  refine tsum_congr fun i => ?_
  simp only [old,inner_smul_left,integral_const_mul,norm_mul,mul_pow,
    RCLike.norm_conj,amp_sq hu]

lemma source_range (hu : u.IsState) (n : Space d → Direction)
    (P : Space d → Line) (hp : ∀ᵐ x ∂volume, ∀ v, P x v = u.P x v) :
    ∀ᵐ x ∂volume, ∀ c, P x ((source hu n).A x c) = (source hu n).A x c := by
  apply (old hu).fixes n P
  intro i
  rcases (hu.weights i).1.eq_or_lt with he|he
  · exact Eventually.of_forall fun x => by simp [old,amp,← he]
  filter_upwards [hp,hu.aligned i he] with x hx ha
  simp only [old,map_smul]
  rw [hx,ha]

lemma source_kinetic (hu : u.IsState) (n : Space d → Direction)
    (P : Space d → Line) (hp : ∀ᵐ x ∂volume, x ∈ u.occupied → ∀ v, P x v = u.P x v) :
    ∀ᵐ x ∂volume, (∑ a, costSq d (P x) ((source hu n).D a x)) = u.kineticAt x := by
  have hoff : ∀ᵐ x ∂volume, ∀ i, 0 < u.ν i → ∀ a, x ∉ u.occupied → u.grad i a x = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : 0 < u.ν i
    · exact (ae_all_iff.mpr (TiltCost.grad_off hu hi)).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ h => False.elim (hi h)
  filter_upwards [source_cost hu n,hp,hoff] with x hx h hzero
  rw [hx,Orbitals.kineticAt]
  refine tsum_congr fun i => ?_
  rcases (hu.weights i).1.eq_or_lt with he|he
  · simp [← he]
  by_cases ho : x ∈ u.occupied
  · simp only [term,h ho]
  simp [term,hzero i he _ ho,Orbitals.P,ho]

end RoundDrop.Splice
