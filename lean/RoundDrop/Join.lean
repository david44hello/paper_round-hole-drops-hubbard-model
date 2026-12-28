-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.Local
public import RoundDrop.Recovery

@[expose] public section
noncomputable section
namespace RoundDrop

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped Classical

variable {d : Dim}

structure Cutoff where
  θ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ θ
  partner : ContDiff ℝ ∞ (fun x => Real.sqrt (1 - θ x ^ 2))
  range : ∀ x, θ x ∈ Set.Icc (0 : ℝ) 1
  before : ∀ x, x ≤ 1 → θ x = 0
  after : ∀ x, 2 ≤ x → θ x = 1

/-- A cube with a chosen orientation. For a half space the first axis
is chosen as its outward normal. -/
structure Window (d : Dim) where
  z : Space d
  U : Space d ≃ₗᵢ[ℝ] Space d
  s : ℝ

inductive Exterior
  | full | empty | half
  deriving DecidableEq

namespace Window
variable (Q : Window d)

def coord (x : Space d) := Q.U.symm (x - Q.z)
def height (x : Space d) := Q.coord x (firstAxis d)
def depth (x : Space d) := Q.s - ⨆ i, |Q.coord x i|
def inside (w : ℝ) := {x | -4*w < Q.depth x}
def band (w : ℝ) := {x | 0 < Q.depth x ∧ Q.depth x < 4*w}
def cut (θ : Cutoff) (w : ℝ) (x : Space d) := θ.θ (Q.depth x / w)

def target : Exterior → Set (Space d)
  | .full => Set.univ
  | .empty => ∅
  | .half => {x | Q.height x < 0}

def tail : Exterior → Space d → ℝ
  | .full => fun _ => 1
  | .empty => fun _ => 0
  | .half => fun x => min 1 (max (-Q.height x) 0)

def fee (e : Exterior) (u : Orbitals d) (w B r : ℝ) :=
  Q.s^(d.toNat - 1) / w +
    volume.real (Q.band w ∩ symmDiff u.occupied (Q.target e)) / w +
    B * u.defect (Metric.cthickening r (Q.band w))

def followsWall (e : Exterior) (w : ℝ) (c : Layer d) : Prop :=
  c.Valid ∧
    (∀ᵐ x ∂volume, Q.depth x ≤ -w → x ∉ c.core.occupied) ∧
    (∀ x, -w/2 ≤ Q.depth x → c.ψ x = 0) ∧
    ∀ x, Q.depth x ≤ -w → c.ψ x = Q.tail e x

def retains (w : ℝ) (u : Orbitals d) (c : Layer d) : Prop :=
  ∀ v : Wave d, (∀ᵐ x ∂volume, Q.depth x ≤ 3*w → v x = 0) →
    c.core.gammaForm v = u.gammaForm v

def expected (e : Exterior) : ℝ :=
  if e = .half then sigma d * (2*Q.s)^(d.toNat - 1) else 0
end Window

def Controlled (u : Orbitals d) (C₀ : ℝ) :=
  u.IsState ∧ (∀ᵐ x ∂volume, u.rho x ≤ C₀) ∧ u.UnitBound C₀

/-- Lifting the same constants across all three choices of exterior. -/
def WindowEstimate (d : Dim)
    (claim : Cutoff → Window d → Exterior → Orbitals d → ℝ → ℝ → Prop) : Prop :=
  ∀ θ : Cutoff, ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ, 0 < C ∧
    ∀ w : ℝ, 1 ≤ w → ∃ B r s₀ : ℝ, 0 < B ∧ 0 < r ∧ 1 ≤ s₀ ∧
      ∀ (Q : Window d) (e : Exterior) (u : Orbitals d),
        s₀ ≤ Q.s → Controlled u C₀ → claim θ Q e u w (C * Q.fee e u w B r)

/-- Lemma 3.2. Equality of kernels in the interior is expressed by
the quadratic form on all vectors supported there. -/
def Joining (d : Dim) : Prop :=
  WindowEstimate d fun θ Q e u w err =>
    ∃ c : Layer d, Q.followsWall e w c ∧ Q.retains w u c ∧
      c.energyIn (Q.inside w) ≤ u.cutoffEnergy (Q.cut θ w) + err

/-- Proposition 4.3. -/
def CubeBound (d : Dim) : Prop :=
  WindowEstimate d fun θ Q e u w err =>
    Q.expected e - err ≤ u.cutoffEnergy (Q.cut θ w)

/-- Energy inequality for a completed window, before paying for the join. -/
def CompletedBound (d : Dim) : Prop :=
  ∀ (Q : Window d) (e : Exterior) (w : ℝ) (c : Layer d),
    1 ≤ Q.s → 1 ≤ w → Q.followsWall e w c → Q.expected e ≤ c.energyIn (Q.inside w)

theorem cube_of_joining (h : Joining d) (hc : CompletedBound d) : CubeBound d := by
  intro θ C₀ h₀
  obtain ⟨C,hC,h⟩ := h θ C₀ h₀
  refine ⟨C,hC,fun w hw => ?_⟩
  obtain ⟨B,r,s₀,hB,hr,hs,h⟩ := h w hw
  refine ⟨B,r,s₀,hB,hr,hs,fun Q e u hQ hu => ?_⟩
  obtain ⟨c,hm,_,he⟩ := h Q e u hQ hu
  exact sub_le_iff_le_add.mpr ((hc Q e w c (hs.trans hQ) hw hm).trans he)

end RoundDrop
