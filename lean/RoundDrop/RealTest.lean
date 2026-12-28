-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Multiplier
public import HubbardRegion.Variation.RadialTest

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Variation HubbardRegion.Closure
variable {d : Dim} {j : ℕ} {F G : Tuple d j} {e : Fin j → ℝ}

def pairingC (F : Tuple d j) (x : Space d) (v w : Spinor) : ℂ :=
  ⟪project F x v, project F x w⟫_ℂ +
    (alpha d : ℂ) * ⟪v - project F x v, w - project F x w⟫_ℂ

lemma pairingC_real (F : Tuple d j) (x : Space d) (v w : Spinor) :
    RCLike.re (pairingC F x v w) = pairingQ F x v w := by
  simp only [pairingC,pairingQ,Closure.inner_re,RCLike.re_to_complex,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma pairingC_int (hf : SobolevTuple (whole d) F)
    {u v : Space d → Spinor} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => pairingC F x (u x) (v x)) volume := by
  have hs : Square volume F := ⟨fun i => (hf i).1, fun i a => ((hf i).2 a).1⟩
  have hp := hs.projected hu
  have hq := hs.projected hv
  exact (intInner hp hq).add ((intInner (hu.sub hp) (hv.sub hq)).const_mul (alpha d : ℂ))

lemma real_eigen_test (hf : SobolevTuple (whole d) F) (he : EigenTuple (whole d) F e)
    (hg : SobolevTuple (whole d) G) (i : Fin j)
    (hp : ∀ᵐ x ∂volume, project F x (G.value i x) = G.value i x) :
    (∫ x, ∑ a, pairingQ F x (F.grad i a x) (G.grad i a x)) =
      e i * (∫ x, ⟪F.value i x,G.value i x⟫_ℝ) := by
  let P := fun x => ∑ a, pairingC F x (F.grad i a x) (G.grad i a x)
  have hP : Integrable P volume := integrable_finsetSum _ fun a _ =>
    pairingC_int hf ((hf i).2 a).1 ((hg i).2 a).1
  have heq : (∫ x in phase F, P x) = (e i : ℂ) * ∫ x, ⟪F.value i x,G.value i x⟫_ℂ :=
    he i _ _ (hg i) hp
  have hz : (∫ x in phase F, P x) = ∫ x, P x := by
    have hs : Square volume F := ⟨fun k => (hf k).1, fun k a => ((hf k).2 a).1⟩
    rw [← integral_indicator₀ hs.phase]
    apply integral_congr_ae
    filter_upwards [vanish_tuple hf] with x hx
    by_cases hb : x ∈ phase F
    · exact Set.indicator_of_mem hb _
    simp [hb,P,pairingC,hx hb i,project]
  rw [hz] at heq
  have h := integral_re hP
  rw [heq] at h
  have hi : Integrable (fun x => ⟪F.value i x,G.value i x⟫_ℂ) volume :=
    intInner (hf i).1 (hg i).1
  simp only [P,map_sum,pairingC_real] at h
  simp_rw [Closure.inner_re]
  rw [integral_re hi,h]
  simp

lemma mixed_eigen (hf : SobolevTuple (whole d) F) (he : EigenTuple (whole d) F e)
    (hg : SobolevTuple (whole d) G)
    (hp : ∀ i, ∀ᵐ x ∂volume, project F x (G.value i x) = G.value i x) :
    (∫ x, mixedK F G x) = ∫ x, ∑ i, e i * ⟪F.value i x,G.value i x⟫_ℝ := by
  have hv (i : Fin j) : Integrable (fun x => ⟪F.value i x,G.value i x⟫_ℝ) volume :=
    intReal (hf i).1 (hg i).1
  have hg' (i : Fin j) : Integrable
      (fun x => ∑ a, pairingQ F x (F.grad i a x) (G.grad i a x)) volume :=
    integrable_finsetSum _ fun a _ => pairingQ_integrable hf ((hf i).2 a).1 ((hg i).2 a).1
  unfold mixedK
  rw [integral_finsetSum _ (fun i _ => hg' i),
    integral_finsetSum _ (fun i _ => (hv i).const_mul (e i))]
  exact Finset.sum_congr rfl fun i _ =>
    (real_eigen_test hf he hg i (hp i)).trans (integral_const_mul _ _).symm

end RoundDrop
