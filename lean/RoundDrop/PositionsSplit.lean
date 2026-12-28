-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Resolve

@[expose] public section
noncomputable section
namespace RoundDrop.Positions

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Discrete
open scoped Matrix ComplexOrder

variable {d : Dim} {V : Type} {K : Kernel V}

section Matrix
variable {I : Type} [Fintype I] {A P : Matrix I I ℂ}

/-- A positive contraction on the range of a projection can be varied by
plus or minus A-A². Both new matrices are still positive contractions. -/
lemma defect_positive (ha : A.PosSemidef) (hb : (P-A).PosSemidef)
    (hp : P.IsHermitian) (he : P*P = P) : (A - A*A).PosSemidef := by
  have hl := image_le ha hb hp he
  have hr : A*P = A := by
    simpa only [Matrix.conjTranspose_mul,ha.1.eq,hp.eq] using
      congrArg (fun M : Matrix I I ℂ => Mᴴ) hl
  have h := (ha.conjTranspose_mul_mul_same (P-A)).add (hb.conjTranspose_mul_mul_same A)
  rw [hb.1.eq,ha.1.eq] at h
  convert h using 1
  rw [sub_mul,hl,mul_sub,sub_mul,hr,mul_sub,hr,sub_mul,mul_assoc A A P,hr]
  abel

lemma perturb_positive (ha : A.PosSemidef) (hb : (P-A).PosSemidef)
    (hp : P.IsHermitian) (he : P*P = P) {t : ℝ} (ht : |t| ≤ 1) :
    (A + t • (A-A*A)).PosSemidef := by
  rcases le_total 0 t with ht'|ht'
  · exact ha.add ((defect_positive ha hb hp he).smul ht')
  have hm : (A*A).PosSemidef := by
    simpa only [ha.1.eq] using Matrix.posSemidef_conjTranspose_mul_self A
  have h1 : 0 ≤ 1+t := by linarith [(abs_le.mp ht).1]
  convert (ha.smul h1).add (hm.smul (neg_nonneg.mpr ht')) using 1
  rw [add_smul,one_smul,neg_smul,smul_sub]
  abel

lemma perturb_upper (ha : A.PosSemidef) (hb : (P-A).PosSemidef)
    (hp : P.IsHermitian) (he : P*P = P) {t : ℝ} (ht : |t| ≤ 1) :
    (P - (A + t • (A-A*A))).PosSemidef := by
  have hl := image_le ha hb hp he
  have hr : A*P = A := by
    simpa only [Matrix.conjTranspose_mul,ha.1.eq,hp.eq] using
      congrArg (fun M : Matrix I I ℂ => Mᴴ) hl
  have h' : (P-(P-A)).PosSemidef := by rwa [sub_sub_cancel]
  convert perturb_positive hb h' hp he (t := -t) (by rwa [abs_neg]) using 1
  rw [sub_mul,mul_sub,mul_sub,he,hl,hr,
    show P - A - (P - A - (A - A * A)) = A - A * A by abel,neg_smul]
  abel

end Matrix

/-- The finite one-body defect, Tr(Γ-Γ²), on the measured set. -/
def impurity (K : Kernel V) :=
  ((restricted K - restricted K * restricted K).trace).re

open Classical in
def correction (K : Kernel V) (x y : V) : SpinMatrix :=
  if hx : x ∈ K.sites then if hy : y ∈ K.sites then
    Matrix.of fun a b => (restricted K - restricted K * restricted K)
      (⟨x,hx⟩,a) (⟨y,hy⟩,b)
  else 0 else 0

def vary (K : Kernel V) (t : ℝ) : Kernel V :=
  ⟨K.sites,K.P,fun x y => K.Γ x y + t • correction K x y⟩

def changed (K : Kernel V) (t : ℝ) : Matrix (↥K.sites × Fin 2) (↥K.sites × Fin 2) ℂ :=
  restricted (vary K t)

lemma restricted_vary (K : Kernel V) (t : ℝ) :
    changed K t = restricted K + t • (restricted K - restricted K * restricted K) := by
  classical
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [changed,vary,restricted,correction]
  rfl

theorem vary_valid (h : AdmissibleKernel K) {t : ℝ} (ht : |t| ≤ 1) :
    AdmissibleKernel (vary K t) := by
  classical
  refine ⟨h.1,?_,?_⟩
  · intro x hx
    change x ∉ K.sites at hx
    obtain ⟨hp,hxy⟩ := h.2.1 x hx
    exact ⟨hp,fun y => by simp [vary,correction,hx,(hxy y).1,(hxy y).2]⟩
  have ha : (restricted K).PosSemidef ∧ (fibreMatrix K - restricted K).PosSemidef := h.2.2
  obtain ⟨hp,he⟩ := fibre_orthogonal h
  change (changed K t).PosSemidef ∧ (fibreMatrix K - changed K t).PosSemidef
  rw [restricted_vary]
  exact ⟨perturb_positive ha.1 ha.2 hp he ht,perturb_upper ha.1 ha.2 hp he ht⟩

lemma count_trace (K : Kernel V) : particleCount K = (restricted K).trace.re := by
  classical
  rw [particleCount,← Finset.sum_coe_sort]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,restricted,Matrix.of_apply,
    Complex.re_sum]

lemma count_vary (K : Kernel V) (t : ℝ) :
    particleCount (vary K t) = particleCount K + t * impurity K := by
  rw [count_trace]
  change (changed K t).trace.re = _
  rw [restricted_vary,Matrix.trace_add,Matrix.trace_smul,Complex.add_re,count_trace]
  simp [impurity]

lemma bond_vary (K : Kernel V) (t a : ℝ) (x y : V) :
    bondContribution (vary K t) a x y + bondContribution (vary K (-t)) a x y =
    bondContribution K a x y + bondContribution K a x y := by
  simp only [bondContribution,vary,neg_smul,← Complex.add_re,← Matrix.trace_add,← mul_add]
  congr 3
  abel

/-- The two variations cost exactly twice the original kinetic energy,
including the block average and the varying line projections. -/
theorem form_vary [Fintype V] [AddCommGroup V] (K : Kernel V) (t a : ℝ) (N S : ℕ)
    (e : Fin d.toNat → V) :
    differenceForm d (vary K t) a N S e + differenceForm d (vary K (-t)) a N S e =
    differenceForm d K a N S e + differenceForm d K a N S e := by
  simp only [differenceForm,blockAverage,tsum_fintype,← Finset.sum_add_distrib,
    ← add_div,bond_vary]

end RoundDrop.Positions
