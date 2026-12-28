-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Spectrum
public import RoundDrop.SpinTrace
public import RoundDrop.WindowFrames
public import HubbardRegion.Gram.Bound
public import HubbardRegion.Existence.Bounds

@[expose] public section
noncomputable section
namespace RoundDrop.SpectralWindow

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Ortho

abbrev Wave (d : Dim) := Lp Spinor 2 (volume : Measure (Space d))
abbrev Jets (d : Dim) := PiLp 2 fun _ : Fin d.toNat => WithLp 2 (Wave d × Wave d)

variable {d : Dim} {j k : ℕ} {F : Tuple d j}

lemma proj_add (F : Tuple d j) (s : Space d) (u v : Spinor) :
    project F s (u+v) = project F s u + project F s v := by
  simp only [project, inner_add_right, add_smul, Finset.sum_add_distrib, smul_add]

lemma proj_smul (F : Tuple d j) (s : Space d) (z : ℂ) (u : Spinor) :
    project F s (z • u) = z • project F s u := by
  simp only [project, inner_smul_right, mul_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- A graph in two Hilbert spaces. The second coordinate records the parallel
derivatives and the normal derivatives weighted by the square root of α.
The witnesses are representatives of the same H¹ form used in energiesOn. -/
def Realizes (F : Tuple d j) (x : Wave d) (y : Jets d) : Prop :=
  ∃ (f : Space d → Spinor) (g : Fin d.toNat → Space d → Spinor),
    H1 (whole d) f g ∧ ⇑x =ᵐ[volume] f ∧
    (∀ᵐ s ∂volume, project F s (f s) = f s) ∧
    ∀ a, (⇑(y a).fst =ᵐ[volume] fun s => project F s (g a s)) ∧
      (⇑(y a).snd =ᵐ[volume] fun s => Real.sqrt (alpha d) • (g a s - project F s (g a s)))

variable {x x' : Wave d} {y y' : Jets d}

lemma Realizes.add (h : Realizes F x y) (h' : Realizes F x' y') :
    Realizes F (x+x') (y+y') := by
  obtain ⟨f,g,hf,hx,hp,hy⟩ := h
  obtain ⟨u,v,hu,hu',hq,hv⟩ := h'
  refine ⟨f+u,g+v,⟨hf.1.add hu.1,fun a => ⟨((hf.2 a).1.add (hu.2 a).1),
    weak_add (hf.2 a).2 (hu.2 a).2⟩⟩,
    (Lp.coeFn_add _ _).trans (hx.add hu'),?_,fun a => ⟨?_,?_⟩⟩
  · filter_upwards [hp,hq] with s hs ht
    simp [proj_add,hs,ht]
  · refine (Lp.coeFn_add (y a).fst (y' a).fst).trans ?_
    filter_upwards [(hy a).1,(hv a).1] with s hs ht
    simp only [Pi.add_apply,hs,ht,proj_add]
  · refine (Lp.coeFn_add (y a).snd (y' a).snd).trans ?_
    filter_upwards [(hy a).2,(hv a).2] with s hs ht
    simp only [Pi.add_apply,hs,ht,proj_add,← smul_add,add_sub_add_comm]

lemma Realizes.smul (h : Realizes F x y) (z : ℂ) : Realizes F (z • x) (z • y) := by
  obtain ⟨f,g,hf,hx,hp,hy⟩ := h
  refine ⟨z • f,z • g,⟨hf.1.const_smul z, fun a => ⟨(hf.2 a).1.const_smul z,
    weak_smul (hf.2 a).2 z⟩⟩, (Lp.coeFn_smul z x).trans ?_,?_,fun a => ⟨?_,?_⟩⟩
  · filter_upwards [hx] with s hs
    simp [hs]
  · filter_upwards [hp] with s hs
    simp [proj_smul,hs]
  · refine (Lp.coeFn_smul z (y a).fst).trans ?_
    filter_upwards [(hy a).1] with s hs
    simp [hs,proj_smul]
  · refine (Lp.coeFn_smul z (y a).snd).trans ?_
    filter_upwards [(hy a).2] with s hs
    simp only [Pi.smul_apply,hs,proj_smul,← smul_sub]
    exact smul_comm _ _ _

lemma Realizes.sub (h : Realizes F x y) (h' : Realizes F x' y') :
    Realizes F (x-x') (y-y') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

lemma realizes_zero (F : Tuple d j) : Realizes F 0 0 := by
  refine ⟨0,0,⟨MemLp.zero,fun a => ⟨MemLp.zero,?_⟩⟩,Lp.coeFn_zero ..,
    Eventually.of_forall fun s => by simp [project],fun a => ?_⟩
  · refine ⟨continuous_const.locallyIntegrable, continuous_const.locallyIntegrable, ?_⟩
    intros
    simp
  · constructor <;> exact (Lp.coeFn_zero ..).trans (Eventually.of_forall fun s => by simp [project])

lemma realizes_synth {u : Fin k → Wave d} {v : Fin k → Jets d}
    (h : ∀ i, Realizes F (u i) (v i)) (c : Coeff k) :
    Realizes F (synth u c) (synth v c) := by
  suffices ∀ s : Finset (Fin k), Realizes F (∑ i ∈ s, c i • u i) (∑ i ∈ s, c i • v i) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using realizes_zero F
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ((h i).smul _).add ih

def occupied (hf : Competitor (whole d) F) (i : Fin j) : Wave d :=
  (tupleL2 hf i).toLp (F.value i)

def derivatives {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (hf : Competitor (whole d) F) (hg : H1 (whole d) f g) : Jets d :=
  WithLp.toLp 2 fun a =>
    let h : MemLp (g a) 2 volume := (hg.2 a).1
    let p := tupleProjectedLp hf _ h
    WithLp.toLp 2 (p.toLp _, ((h.sub p).const_smul (Real.sqrt (alpha d))).toLp _)

lemma derivatives_spec {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (hf : Competitor (whole d) F) (hg : H1 (whole d) f g) (a : Fin d.toNat) :
    (⇑(derivatives hf hg a).fst =ᵐ[volume] fun s => project F s (g a s)) ∧
    (⇑(derivatives hf hg a).snd =ᵐ[volume] fun s =>
      Real.sqrt (alpha d) • (g a s - project F s (g a s))) := by
  have h : MemLp (g a) 2 volume := (hg.2 a).1
  have p := tupleProjectedLp hf _ h
  exact ⟨p.coeFn_toLp, ((h.sub p).const_smul (Real.sqrt (alpha d))).coeFn_toLp⟩

lemma realizes_derivatives {f : Space d → Spinor} {g : Fin d.toNat → Space d → Spinor}
    (hf : Competitor (whole d) F) (hg : H1 (whole d) f g)
    (ha : ∀ᵐ s ∂volume, project F s (f s) = f s) :
    Realizes F (hg.1.toLp f) (derivatives hf hg) := by
  exact ⟨f,g,hg,hg.1.coeFn_toLp,ha,derivatives_spec hf hg⟩

def occupiedDeriv (hf : Competitor (whole d) F) (i : Fin j) : Jets d :=
  derivatives hf (hf.1.1 i)

lemma fixes_value (hf : Competitor (whole d) F) (i : Fin j) :
    ∀ᵐ s ∂volume, project F s (F.value i s) = F.value i s := by
  filter_upwards [hf.1.2.2] with s hs
  by_cases hm : s ∈ phase F
  · obtain ⟨w,hw⟩ := hs
    obtain ⟨u,hu,hl⟩ := line_unit hm hw
    obtain ⟨z,hz⟩ := hl i
    rw [projected_unit hm hu hl,hz,inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
    simp
  · simp [zero_off_phase F hm,project]

lemma occupied_realizes (hf : Competitor (whole d) F) (i : Fin j) :
    Realizes F (occupied hf i) (occupiedDeriv hf i) :=
  realizes_derivatives hf (hf.1.1 i) (fixes_value hf i)

lemma wave_energy (x : Wave d) : (∫ s, ‖x s‖^2) = ‖x‖^2 := by
  have h := integral_re (pairing (Lp.memLp x) (Lp.memLp x))
  rw [← MeasureTheory.L2.inner_def] at h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    RCLike.re_to_complex, Complex.ofReal_re] using h

def jetDensity (y : Jets d) (s : Space d) :=
  ∑ a, (‖(y a).fst s‖^2 + ‖(y a).snd s‖^2)

lemma jet_energy (y : Jets d) :
    Integrable (jetDensity y) volume ∧ (∫ s, jetDensity y s) = ‖y‖^2 := by
  have hi (x : Wave d) := (Lp.memLp x).integrable_norm_pow (p := 2) (by decide)
  have ht (a : Fin d.toNat) : Integrable (fun s => ‖(y a).fst s‖^2 + ‖(y a).snd s‖^2) volume :=
    (hi (y a).fst).add (hi (y a).snd)
  refine ⟨integrable_finsetSum _ (fun a _ => ht a),?_⟩
  unfold jetDensity
  rw [integral_finsetSum _ (fun a _ => ht a),PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => by
    rw [integral_add (hi _) (hi _),wave_energy,wave_energy,WithLp.prod_norm_sq_eq_of_L2]

end RoundDrop.SpectralWindow
