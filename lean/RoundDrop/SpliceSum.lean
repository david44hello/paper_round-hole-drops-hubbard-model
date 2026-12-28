-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceRealize
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Pair (E H : Type) := WithLp 2 (E × H)

def joinRow (A : Row E) (B : Row H) : Row (Pair E H) :=
  A.comp (WithLp.fstL 2 ℂ E H) + B.comp (WithLp.sndL 2 ℂ E H)

omit [CompleteSpace E] [CompleteSpace H] in
lemma joinRow_apply (A : Row E) (B : Row H) (c : Pair E H) :
    joinRow A B c = A c.fst + B c.snd := rfl

lemma joinRow_adjoint (A : Row E) (B : Row H) (v : Spinor) :
    (joinRow A B).adjoint v = WithLp.toLp 2 (A.adjoint v,B.adjoint v) := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right,joinRow_apply,inner_add_left,WithLp.prod_inner_apply]
  simp only [ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma sq_join (A : Row E) (B : Row H) : sq (joinRow A B) = sq A + sq B := by
  simp only [sq,joinRow_adjoint,WithLp.prod_norm_sq_eq_of_L2,Finset.sum_add_distrib]
  rfl

lemma cost_join (P : Line) (A : Row E) (B : Row H) :
    costSq d P (joinRow A B) = costSq d P A + costSq d P B := by
  have hp : P.comp (joinRow A B) = joinRow (P.comp A) (P.comp B) := by
    apply ContinuousLinearMap.ext
    intro c
    rw [ContinuousLinearMap.comp_apply,joinRow_apply,map_add]
    rfl
  have hq : joinRow A B - joinRow (P.comp A) (P.comp B) =
      joinRow (A - P.comp A) (B - P.comp B) := by
    apply ContinuousLinearMap.ext
    intro c
    simp only [sub_apply,joinRow_apply]
    abel
  rw [costSq,hp,hq,sq_join,sq_join,costSq,costSq]
  ring

variable {A : Space d → Row E} {B : Space d → Row H}

omit [CompleteSpace E] [CompleteSpace H] in
lemma precompose_mem (ha : MemLp A 2 volume) (L : H →L[ℂ] E) :
    MemLp (fun x => (A x).comp L) 2 volume :=
  ((ContinuousLinearMap.compL ℂ H E Spinor).flip L).comp_memLp' ha

omit [CompleteSpace E] [CompleteSpace H] in
lemma row_mem (ha : MemLp A 2 volume) (hb : MemLp B 2 volume) :
    MemLp (fun x => joinRow (A x) (B x)) 2 volume :=
  (precompose_mem ha (WithLp.fstL 2 ℂ E H)).add (precompose_mem hb (WithLp.sndL 2 ℂ E H))

theorem response_join (ha : MemLp A 2 volume) (hb : MemLp B 2 volume)
    {v : Space d → Spinor} (hv : MemLp v 2 volume) :
    ‖response (fun x => joinRow (A x) (B x)) v‖^2 =
      ‖response A v‖^2 + ‖response B v‖^2 := by
  have he : response (fun x => joinRow (A x) (B x)) v =
      WithLp.toLp 2 (response A v,response B v) := by
    apply ext_inner_left ℂ
    intro c
    rw [response_pair (row_mem ha hb) hv,WithLp.prod_inner_apply]
    simp only [ response_pair ha hv, response_pair hb hv,
      joinRow_apply,inner_add_left]
    exact integral_add (Ortho.pairing (row_eval ha c.fst) hv) (Ortho.pairing (row_eval hb c.snd) hv)
  rw [he,WithLp.prod_norm_sq_eq_of_L2]
  rfl

namespace Frame

def combine (F : Frame d E) (G : Frame d H) (n : Space d → Direction) : Frame d (Pair E H) where
  A x := joinRow (F.A x) (G.A x)
  D a x := joinRow (F.D a x) (G.D a x)
  n := n

variable {F : Frame d E} {G : Frame d H}

omit [CompleteSpace E] [CompleteSpace H] in
lemma Sobolev.combine (hf : F.Sobolev) (hg : G.Sobolev) (n : Space d → Direction) :
    (F.combine G n).Sobolev := by
  refine ⟨row_mem hf.val hg.val,fun a => row_mem (hf.grad a) (hg.grad a),fun z => ?_⟩
  have hx := hf.weak z.fst
  have hy := hg.weak z.snd
  exact ⟨hx.1.add hy.1,fun a =>
    ⟨((hx.2 a).1).add (hy.2 a).1,Ortho.weak_add (hx.2 a).2 (hy.2 a).2⟩⟩

lemma combine_rho (F : Frame d E) (G : Frame d H) (n : Space d → Direction) (x : Space d) :
    (F.combine G n).rho x = F.rho x + G.rho x := sq_join _ _

lemma combine_cost (F : Frame d E) (G : Frame d H) (n : Space d → Direction)
    (P : Line) (x : Space d) :
    (∑ a, costSq d P ((F.combine G n).D a x)) =
      (∑ a, costSq d P (F.D a x)) + ∑ a, costSq d P (G.D a x) := by
  simp only [combine,cost_join,Finset.sum_add_distrib]

end Frame
end RoundDrop.Splice
