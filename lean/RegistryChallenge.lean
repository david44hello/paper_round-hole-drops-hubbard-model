-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Extracted and adapted lattice definitions from HubbardFerro.Model and HubbardSurface.Model
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import Mathlib

/-! # Strong Enough Repulsion Makes Large Drops of Holes Round in the Square and Cubic Hubbard Models

The three main results of version 1, by Dave Goel. We use two named
geometric hypotheses, Isoperimetry and DeGiorgi. Dimensions are
two and three. The hopping is one, U is positive and L is even with L ≥ 4.
For each sufficiently large hole count j, the lattice thresholds may depend
on j. This file contains only the comparison statements and their definitions. -/

@[expose] public section

noncomputable section

section LatticeDefinitions
attribute [-instance] CStarModule.toInner Coalgebra.IsFrobenius.instFinite Module.Invertible.instFinite
attribute [local instance high] FiniteDimensional.finiteDimensional_self

namespace HubbardCoexistence

/-! ## The model -/

section ModelPart

/-- Spatial dimension of the hypercubic lattice `Λ = (ℤ / Lℤ)^d`: `d = 2` (square) or `d = 3` (simple cubic). -/
inductive Dim where
  | d2
  | d3
  deriving DecidableEq, Repr

/-- Natural-number dimension `2` or `3`. -/
def Dim.toNat : Dim → ℕ
  | .d2 => 2
  | .d3 => 3

/-- Real-number dimension `2` or `3`. -/
def Dim.toReal : Dim → ℝ
  | .d2 => 2
  | .d3 => 3

/-- Which of the two Hamiltonians is considered: centered repulsive Hubbard or projected `t-J`. -/
inductive Model where
  | hubbard
  | tJ
  deriving DecidableEq, Repr

/-- Admissible even torus side length `L ≥ 4`. -/
def IsEvenTorusSize (L : ℕ) : Prop :=
  4 ≤ L ∧ Even L

/-- Number of lattice sites `N = L^d` on the torus `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1`. -/
def torusSites (d : Dim) (L : ℕ) : ℕ :=
  L ^ d.toNat

/-- Effective antiferromagnetic exchange coupling `J = 4 / U` in unit-hopping convention `t = 1`, for `U > 0`. -/
def exchangeJ (U : ℝ) : ℝ :=
  4 / U

/-- The length scale `R = J^{-1 / (d + 2)} = (4 / U)^{-1 / (d + 2)}`, for `U > 0`. -/
def polaronR (d : Dim) (U : ℝ) : ℝ :=
  (exchangeJ U) ^ (-(1 : ℝ) / (d.toReal + 2))

/-- Hole density `δ = h / N` on `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1` and `h ≤ N`. -/
def holeDensity (d : Dim) (L h : ℕ) : ℝ :=
  (h : ℝ) / (torusSites d L : ℝ)

/-- Hubbard excess energy `X_h = E_h - E_0 - h (U / 2 - 2 d)`. -/
def excessX (d : Dim) (E_h E_0 U : ℝ) (h : ℕ) : ℝ :=
  E_h - E_0 - (h : ℝ) * (U / 2 - 2 * d.toReal)

/-- Projected `t-J` excess energy `Y_h = F_h - F_0 + 2 d h`. -/
def excessY (d : Dim) (F_h F_0 : ℝ) (h : ℕ) : ℝ :=
  F_h - F_0 + 2 * d.toReal * (h : ℝ)

end ModelPart

/-! ## Fermionic Fock space and the Hubbard and projected `t-J` Hamiltonians -/

section FockPart

open scoped BigOperators InnerProductSpace

section Fermions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fermionic Fock space over the orbitals `ι`, in the occupation-number basis: the basis vector
of `S : Finset ι` has exactly the orbitals in `S` occupied. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℂ (Finset ι)

/-- Exchange sign of two orbitals in a fixed enumeration of `ι`. -/
def orbSign (k i : ι) : ℝ :=
  if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1

/-- Jordan--Wigner sign `(-1)^{number of occupied orbitals of S before i}`. -/
def jwSign (i : ι) (S : Finset ι) : ℝ := ∏ k ∈ S, orbSign k i

/-- Annihilation operator `c_i`. -/
def annihilate (i : ι) : Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S => if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S)
  map_add' ψ χ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' z ψ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Creation operator `c_i†`, the adjoint of `c_i`. -/
def create (i : ι) : Module.End ℂ (Fock ι) := LinearMap.adjoint (annihilate i)

/-- Vectors with exactly `n` electrons. -/
def electronSector (ι : Type*) [Fintype ι] (n : ℕ) : Submodule ℂ (Fock ι) where
  carrier := {ψ | ∀ S : Finset ι, S.card ≠ n → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The infimum of the real part of `⟨ψ, A ψ⟩` over unit vectors of `K`. For a self-adjoint `A`, like the
Hamiltonians below, `⟨ψ, A ψ⟩` is real, and this is the ground energy of `A` on the subspace `K`. By the
convention for `sInf ∅` the value is `0` when `K` is the zero space, which does not occur
in the theorems. -/
def groundEnergy (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}

end Fermions

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Electron number `n_x = ∑_σ c†_{xσ} c_{xσ}`. -/
def siteNumber (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, create (x, σ) * annihilate (x, σ)

/-- Nearest-neighbour hopping with unit amplitude,
`V_hop = -∑_{⟨xy⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ})`, written as a sum over ordered pairs. -/
def hoppingOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  -∑ x : V, ∑ y : V, if G.Adj x y then
      ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0

/-- Centered Hubbard Hamiltonian `H = V_hop + (U/2) ∑_x (n_x - 1)^2`, repulsive for `U > 0`. -/
def hubbardOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + ((U / 2 : ℝ) : ℂ) • ∑ x : V, (siteNumber x - 1) ^ 2

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Local spin component `S^a_x = ∑_{σ,τ} c†_{xσ} (σ^a_{στ} / 2) c_{xτ}`. It vanishes on empty and on
doubly occupied sites. -/
def spinOp (a : Fin 3) (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))

/-- Projection onto single occupation of `x`, as the polynomial `n_x (2 - n_x)`. -/
def singleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) := siteNumber x * (2 - siteNumber x)

/-- Singlet projection `P_{xy}` of two distinct sites: zero unless both are singly occupied, and
`1/4 - S_x · S_y` there. -/
def singletOp (x y : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 4 : ℂ) • (singleOp x * singleOp y) - ∑ a : Fin 3, spinOp a x * spinOp a y

/-- An occupation set without doubly occupied sites. -/
def NoDouble (S : Finset (V × Fin 2)) : Prop := ∀ x : V, ¬((x, 0) ∈ S ∧ (x, 1) ∈ S)

instance : DecidablePred (NoDouble (V := V)) := fun S => by unfold NoDouble; infer_instance

/-- The projected space without double occupation. -/
def projectedSpace (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ S : Finset (V × Fin 2), ¬NoDouble S → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The projection `Π` onto `projectedSpace`. -/
def projectionOp (V : Type*) [Fintype V] [DecidableEq V] :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if NoDouble S then ψ S else 0
  map_add' ψ χ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]
  map_smul' z ψ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]

/-- Projected `t-J` Hamiltonian `H_{tJ} = Π V_hop Π - J ∑_{⟨xy⟩} P_{xy}`. The sum over unoriented
bonds is written as half the sum over ordered pairs. -/
def tJOp (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) : Module.End ℂ (Fock (V × Fin 2)) :=
  projectionOp V * hoppingOp G * projectionOp V -
    ((J / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- Hubbard ground energy with `n` electrons on the finite graph `G`, for `n ≤ 2 |V|`. -/
def hubbardEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (hubbardOp G U) (electronSector (V × Fin 2) n)

/-- Projected `t-J` ground energy with `n` electrons on the finite graph `G`, for `n ≤ |V|`. -/
def tJEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (tJOp G J) (projectedSpace V ⊓ electronSector (V × Fin 2) n)

end Lattice

section Torus

/-- Sites of the periodic lattice `(ℤ / Lℤ)^d`, for `L ≥ 1`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbour graph of `(ℤ / Lℤ)^d`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d L : ℕ) : DecidableRel (torusGraph d L).Adj := fun x y => by
  unfold torusGraph; infer_instance

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Hubbard ground energy `E_h` at `N - h` electrons on `(ℤ / Lℤ)^d`, for `h ≤ N`. (For `h > N` the
truncated subtraction gives zero electrons.) -/
def torusE (h : ℕ) : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L - h)

/-- Projected `t-J` ground energy `F_h` at `h` holes and `J = 4 / U` on `(ℤ / Lℤ)^d`, for `U > 0` and `h ≤ N`. -/
def torusF (h : ℕ) : ℝ := tJEnergy (torusGraph d.toNat L) (exchangeJ U) (torusSites d L - h)

/-- `X_h = E_h - E_0 - h (U/2 - 2d)`. -/
def torusX (h : ℕ) : ℝ := excessX d (torusE d L U h) (torusE d L U 0) U h

/-- `Y_h = F_h - F_0 + 2 d h`. -/
def torusY (h : ℕ) : ℝ := excessY d (torusF d L U h) (torusF d L U 0) h

end Torus

end FockPart

/-! ## The exchange density -/

section ExchangePart

open scoped BigOperators

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of the singlet projections over the unoriented bonds of `G`. -/
def exchangeOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- `A(G)`: the supremum of the exchange sum over unit vectors with one electron on every site, written
as minus the ground energy of its negative. -/
def undopedMax (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -groundEnergy (-exchangeOp G)
    (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V))

end Exchange

/-- The exchange density on even tori. The library proves that this limit superior is a positive limit for both dimensions. -/
def exchangeDensity (d : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d)
    Filter.atTop

end ExchangePart

/-! ## Ground states -/

section StatesPart

open scoped BigOperators InnerProductSpace

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation `tr (A ρ)` of a self-adjoint operator in the state with density operator `ρ`. -/
def stateExpect (A ρ : Module.End ℂ (Fock ι)) : ℝ := (LinearMap.trace ℂ (Fock ι) (A * ρ)).re

/-- Ground states of a self-adjoint operator `A` on `K`, pure or mixed: positive operators `ρ` of trace one that are carried by
`K` and have the lowest expectation of `A`. -/
def IsGroundState (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K ∧
    stateExpect A ρ = groundEnergy A K

end Vectors

end StatesPart
end HubbardCoexistence

namespace HubbardFerro

open Filter Topology MeasureTheory HubbardCoexistence
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-- For U > 0 and h ≤ N, ground states, pure or mixed, of the projected `t-J` Hamiltonian `H_{tJ}` (`J = 4/U`) with `N - h` electrons. -/
def IsTJGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (tJOp (torusGraph d.toNat L) (exchangeJ U))
    (projectedSpace (Site d.toNat L) ⊓ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ

/-- For U > 0 and h ≤ N, projected states with h holes and energy at most F_h + η. -/
def IsNearTJGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) (η : ℝ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
    stateExpect (tJOp (torusGraph d.toNat L) (exchangeJ U)) ρ ≤ torusF d L U h + η

/-- Volume `τ_d` of the unit ball in `ℝ^d`: `τ_2 = π`, `τ_3 = 4π / 3`. -/
def unitBallVol : Dim → ℝ
  | .d2 => Real.pi
  | .d3 => 4 * Real.pi / 3

/-- The semiclassical constant `L_{1,d} = (1 / (1 + d/2)) * τ_d / (2π)^d`. -/
def fermiL1 (d : Dim) : ℝ :=
  (1 + d.toReal / 2)⁻¹ * (unitBallVol d / (2 * Real.pi) ^ d.toNat)

/-- Density `ϱ(m) = (τ_d / (2π)^d) m^{d/2}` of spinless fermions with Fermi energy `m ≥ 0` in `ℝ^d`. -/
def fermiDensity (d : Dim) (m : ℝ) : ℝ :=
  (unitBallVol d / (2 * Real.pi) ^ d.toNat) * m ^ (d.toReal / 2)

/-- The constant `κ_d > 0` satisfying `L_{1,d} κ_d^{1 + d/2} = a`. -/
def kappaConst (d : Dim) : ℝ :=
  (exchangeDensity d.toNat / fermiL1 d) ^ (2 / (d.toReal + 2))

/-- The critical scaled hole density `ρ_* = ϱ(κ_d)`. -/
def rhoStarConst (d : Dim) : ℝ :=
  fermiDensity d (kappaConst d)

/-- Probability of occupation basis configuration `S` in a density operator `ρ`. -/
def basisProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (S : Finset ι) : ℝ :=
  (⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ).re

end HubbardFerro

namespace HubbardSurface

section WindowModel
set_option backward.proofsInPublic true

-- Use the same numerical and scalar-action instances in both modules.
local instance two_neZero : NeZero (1 + 1 : ℕ) := Nat.instNeZeroSucc
local instance two_lower : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

open Filter Topology MeasureTheory HubbardCoexistence HubbardFerro
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-- Set of empty sites (holes) in an occupation configuration `S`. -/
def emptySites {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (V × Fin 2)) : Finset V :=
  Finset.univ.filter fun x : V => (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S

end WindowModel
end HubbardSurface

end LatticeDefinitions

namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! The continuum problem in physical coordinates. On a flat torus the derivatives
are those of the periodic lift. Integrals and supports live on the quotient. -/

abbrev Period := {r : ℝ // 0 < r}
instance periodPositive (l : Period) : Fact (0 < l.val) := ⟨l.property⟩
abbrev Space (d : Dim) := EuclideanSpace ℝ (Fin d.toNat)
abbrev Torus (d : Dim) (l : Period) := Fin d.toNat → AddCircle l.val
abbrev Spinor := EuclideanSpace ℂ (Fin 2)

structure Geometry (d : Dim) (X : Type) [MeasurableSpace X] where
  vol : Measure X
  cover : Space d → X

variable {d : Dim} {X : Type} [MeasurableSpace X] {j : ℕ}

def axis (i : Fin d.toNat) : Space d := EuclideanSpace.single i 1

structure Field (d : Dim) (X : Type) (j : ℕ) where
  value : Fin j → X → Spinor
  grad : Fin j → Fin d.toNat → X → Spinor

def density (F : Field d X j) (x : X) := ∑ i, ‖F.value i x‖ ^ 2

def phase (F : Field d X j) : Set X := {x | 0 < density F x}

def support [TopologicalSpace X] (D : Geometry d X) (F : Field d X j) : Set X :=
  (D.vol.restrict (phase F)).support

def RankOne (D : Geometry d X) (F : Field d X j) : Prop :=
  ∀ᵐ x ∂D.vol, ∃ χ : Spinor, ∀ i, ∃ z : ℂ, F.value i x = z • χ

/-- On a nonzero rank-one fibre the normalized sum of outer products
is the orthogonal projector onto the common line. It vanishes at zero. -/
def project (F : Field d X j) (x : X) (v : Spinor) : Spinor :=
  ((density F x : ℂ)⁻¹) • ∑ i, ⟪F.value i x, v⟫_ℂ • F.value i x

def gram (D : Geometry d X) (F : Field d X j) : Matrix (Fin j) (Fin j) ℂ :=
  Matrix.of fun i k => ∫ x, ⟪F.value i x, F.value k x⟫_ℂ ∂D.vol

end HubbardRegion

namespace HubbardRegion
open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Physical parameters at finite volume. The torus is always even and has side at least four. -/
structure Sample where
  L : ℕ
  U : ℝ
  valid : IsEvenTorusSize L
  positive : 0 < U

instance (s : Sample) : NeZero s.L := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) s.valid.1)⟩

namespace Sample

def R (s : Sample) (d : Dim) := polaronR d s.U

end Sample

end HubbardRegion

namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

abbrev Sites (d : Dim) (s : Sample) := Site d.toNat s.L
abbrev Operators (d : Dim) (s : Sample) := Module.End ℂ (Fock (Sites d s × Fin 2))

/-- Both the Hubbard and the projected state are allowed to be mixed. -/
def Ground (m : Model) (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) : Prop :=
  j ≤ torusSites d s.L ∧
  match m with
  | .hubbard => IsGroundState (hubbardOp (torusGraph d.toNat s.L) s.U)
      (electronSector (Sites d s × Fin 2) (torusSites d s.L - j)) ρ
  | .tJ => IsTJGround d s.L s.U j ρ

/-- A closed lattice cube can wrap around the torus in any coordinate. -/
def Clustered (d : Dim) (s : Sample) (w : ℝ) (X : Finset (Sites d s)) : Prop :=
  ∃ y : Sites d s, ∀ x ∈ X, ∀ a, (((x a - y a).val : ℕ) : ℝ) ≤ w

open Classical in
/-- Joint event of no double occupancy and one cube containing all empty sites. -/
def clusterProbability (d : Dim) (s : Sample) (w : ℝ) (ρ : Operators d s) : ℝ :=
  ∑ S : Finset (Sites d s × Fin 2),
    if NoDouble S ∧ Clustered d s w (emptySites S) then basisProb ρ S else 0

abbrev Occupation (d : Dim) (s : Sample) := Finset (Sites d s × Fin 2)
abbrev Direction := EuclideanSpace ℝ (Fin 3)

end HubbardRegion

namespace RoundResults

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Period Spinor Torus Field Geometry Ground Operators Sites Occupation
  Sample support axis phase density project gram RankOne clusterProbability Direction)
open scoped ENNReal InnerProductSpace ContDiff

local instance two_lower : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
local instance four_lower : Nat.AtLeastTwo (3 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 3

def whole (d : Dim) : Geometry d (Space d) := ⟨volume, id⟩

def periodic (d : Dim) (l : Period) : Geometry d (Torus d l) where
  vol := Measure.pi (fun _ : Fin d.toNat => (volume : Measure (AddCircle l.val)))
  cover x i := (x i : AddCircle l.val)

/-- Difference of Green values at zero and at twice the first unit vector.
In dimension three the denominator is the discrete Laplacian symbol. -/
def gamma (d : Dim) : ℝ :=
  Dim.casesOn (motive := fun _ => ℝ) d (1 - 2 / Real.pi) (
    ∫ t : UnitAddTorus (Fin 3),
      2 * (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) t : ℂ).im ^ 2 /
        ∑ i : Fin 3, ‖(UnitAddTorus.mFourier (Pi.single i (1 : ℤ)) t : ℂ) - 1‖ ^ 2)

def alpha (d : Dim) := (1 - gamma d) / (1 + gamma d)

variable {d : Dim} {X : Type} [MeasurableSpace X] {j : ℕ}

/-- A weak derivative on the cover, tested against every smooth compactly
supported scalar function. We require local integrability here and impose L² on the base in H1. -/
def WeakPartial (v : Space d) (f g : Space d → Spinor) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • g x) = -(∫ x, (fderiv ℝ φ x v) • f x)

def H1 (D : Geometry d X) (f : X → Spinor) (g : Fin d.toNat → X → Spinor) : Prop :=
  MemLp f 2 D.vol ∧ ∀ a, MemLp (g a) 2 D.vol ∧
    WeakPartial (axis (d := d) a) (f ∘ D.cover) (g a ∘ D.cover)

def kineticDensity (F : Field d X j) (x : X) : ℝ :=
  ∑ i, ∑ a,
    let v := F.grad i a x
    let w := project F x v
    ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2

def kinetic (D : Geometry d X) (F : Field d X j) : ℝ :=
  ∫ x in phase F, kineticDensity F x ∂D.vol

def Admissible (D : Geometry d X) (F : Field d X j) : Prop :=
  (∀ i, H1 D (F.value i) (F.grad i)) ∧ gram D F = 1 ∧ RankOne D F

/-- Restrict the real-valued infimum to finite-energy competitors. -/
def Competitor (D : Geometry d X) (F : Field d X j) : Prop :=
  Admissible D F ∧ D.vol (phase F) ≠ ⊤ ∧ IntegrableOn (kineticDensity F) (phase F) D.vol

def energy (D : Geometry d X) (F : Field d X j) : ℝ :=
  kinetic D F + exchangeDensity d.toNat * (D.vol (phase F)).toReal

def cost (D : Geometry d X) (j : ℕ) : ℝ :=
  sInf {r | ∃ F : Field d X j, Competitor D F ∧ energy D F = r}

def Minimizes (D : Geometry d X) (F : Field d X j) : Prop :=
  Competitor D F ∧ energy D F = cost D j

def spanScale (d : Dim) (C : ℝ) (j : ℕ) := C * (j : ℝ) ^ (1 / d.toReal)

def VolumeEstimate (d : Dim) (C : ℝ) (j : ℕ) (v : ℝ≥0∞) : Prop :=
  v ≠ ⊤ ∧ |v.toReal - (rhoStarConst d)⁻¹ * j| ≤ C * (j : ℝ) ^ (1 - 1 / (2 * d.toReal))

def InCube {d : Dim} {l : Period} (A : Set (Torus d l)) (w : ℝ) : Prop :=
  ∃ y : Torus d l, ∀ x ∈ A, ∀ a, dist (x a) (y a) ≤ w / 2

def ContinuumSize (d : Dim) (C : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (∀ F : Field d (Space d) j, Minimizes (whole d) F →
      (∃ y : Space d, ∀ x ∈ support (whole d) F, ∀ a,
        |x a - y a| ≤ spanScale d C j / 8) ∧
      VolumeEstimate d C j (volume (support (whole d) F))) ∧
    ∀ l : Period, spanScale d C j ≤ l.val →
      cost (periodic d l) j = cost (whole d) j ∧
      ∀ F : Field d (Torus d l) j, Minimizes (periodic d l) F →
        InCube (d := d) (l := l) (support (periodic d l) F) (spanScale d C j / 4) ∧
        VolumeEstimate d C j ((periodic d l).vol (support (periodic d l) F))

def ProjectedSize (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    j ≤ torusSites d s.L → ∀ ρ : Operators d s,
      IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ →
      1 - ζ ≤ clusterProbability d s (spanScale d C j * s.R d / 2) ρ

def HubbardSize (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    (torusSites d s.L : ℝ) ≤ ε * s.U ^ 2 / s.R d ^ 2 →
    ∀ ρ : Operators d s, Ground .hubbard d j s ρ →
      1 - ζ ≤ clusterProbability d s (spanScale d C j * s.R d / 2) ρ

def SizeResult (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ContinuumSize d C ∧
    ∀ j : ℕ, 1 ≤ j → ∀ ζ : ℝ, 0 < ζ → ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧
      ProjectedSize d C j ζ R₀ ε ∧ HubbardSize d C j ζ R₀ ε

def pauliProject (n : Direction) (z : Spinor) : Spinor :=
  WithLp.toLp 2 (Matrix.mulVec
    (((1/2 : ℂ)) • (1 + ∑ a, (n a : ℂ) • pauli a)) z.ofLp)

end RoundResults

namespace RoundResults.Variation
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section Calculus

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative `∂_i u (x)`. -/
def pd (i : Fin d) (u : E d → F) (x : E d) : F := fderiv ℝ u x (EuclideanSpace.single i 1)

end Calculus

/-- The divergence of a vector field. -/
def divergence {d : ℕ} (φ : E d → E d) (x : E d) : ℝ := ∑ i, pd i φ x i

/-- De Giorgi's perimeter, `sup ∫_A div φ` over `C^1` vector fields with compact support and `|φ| ≤ 1`. -/
def perimeter {d : ℕ} (A : Set (E d)) : ℝ≥0∞ :=
  ⨆ φ : {φ : E d → E d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1},
    ENNReal.ofReal (∫ x in A, divergence φ.1 x)

/-- The cube `(-S,S)^d`. -/
def cube (d : ℕ) (S : ℝ) : Set (E d) := {x | ∀ i, |x i| < S}

end RoundResults.Variation

namespace RoundResults

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Period Spinor Torus Field Geometry Ground Operators Sites Occupation
  Sample support axis phase density project gram RankOne clusterProbability Direction)
open scoped ENNReal InnerProductSpace ContDiff

local instance cell_two : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
open scoped FourierTransform Classical

abbrev Tuple (d : Dim) (j : ℕ) := HubbardRegion.Field d (Space d) j
abbrev energyAt (d : Dim) := cost (whole d)
abbrev aCost (d : Dim) := exchangeDensity d.toNat
def stretch (d : Dim) (j : ℕ) := (j : ℝ) ^ (1 / d.toReal)
def power (d : Dim) := 1 - 1 / d.toReal
def surfaceScale (d : Dim) (j : ℕ) := (j : ℝ) ^ power d
def normalized (d : Dim) (j : ℕ) :=
  (energyAt d j - kappaConst d * j) / surfaceScale d j

def radius (d : Dim) : ℝ :=
  ((rhoStarConst d)⁻¹ / volume.real (Metric.ball (0 : Space d) 1)) ^ (1 / d.toReal)
def referenceBall (d : Dim) := Metric.ball (0 : Space d) (radius d)
def area (d : Dim) := (Variation.perimeter (referenceBall d)).toReal
def firstAxis (d : Dim) : Fin d.toNat := ⟨0, by cases d <;> decide⟩

variable {d : Dim}

/-- A countable spectral expansion padded with zero weights for finite rank. -/
structure Orbitals (d : Dim) where
  ν : ℕ → ℝ
  G : ℕ → Space d → Spinor
  grad : ℕ → Fin d.toNat → Space d → Spinor
  spin : Space d → Direction

namespace Orbitals
variable (u : Orbitals d)

def rho (x : Space d) := ∑' i, u.ν i * ‖u.G i x‖ ^ 2
def occupied : Set (Space d) := {x | 0 < u.rho x}
def P (x : Space d) (v : Spinor) :=
  if x ∈ u.occupied then pauliProject (u.spin x) v else 0
def magnet (x : Space d) := u.occupied.indicator u.spin x

def traceH1 (i : ℕ) :=
  u.ν i * (1 + ∑ b, ∫ x, ‖u.grad i b x‖ ^ 2)
def kineticAt (x : Space d) := ∑' i, u.ν i * ∑ b,
  let v := u.grad i b x
  let w := u.P x v
  ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2
def gammaForm (v : Space d → Spinor) :=
  ∑' i, u.ν i * ‖∫ x, ⟪u.G i x, v x⟫_ℂ‖ ^ 2

/-- The state in Section 2.1. Outside its occupied region the projection is zero. -/
structure IsState : Prop where
  weights : ∀ i, u.ν i ∈ Set.Icc (0:ℝ) 1
  h1 : ∀ i, H1 (whole d) (u.G i) (u.grad i)
  gram : ∀ i k, 0 < u.ν i → 0 < u.ν k →
    (∫ x, ⟪u.G i x, u.G k x⟫_ℂ) = if i = k then 1 else 0
  finite : Summable u.traceH1
  bounded : ∃ C : ℝ, ∀ᵐ x ∂volume, u.rho x ≤ C
  compact : ∃ R : ℝ, ∀ᵐ x ∂volume, x ∈ u.occupied → ‖x‖ ≤ R
  measurable : AEStronglyMeasurable u.magnet volume
  unit : ∀ᵐ x ∂volume, x ∈ u.occupied → ‖u.spin x‖ = 1
  aligned : ∀ i, 0 < u.ν i → ∀ᵐ x ∂volume, u.P x (u.G i x) = u.G i x

end Orbitals

def wall (x : Space d) := min 1 (max (-(x (firstAxis d))) 0)

/-- The two summands of a cell are a compactly supported state and a cut-off
Fermi projection. The spin of the latter is p wherever its amplitude is positive. -/
structure Layer (d : Dim) where
  core : Orbitals d
  p : Direction
  ψ : Space d → ℝ

namespace Layer
variable (c : Layer d)

def occupied := c.core.occupied ∪ {x | c.ψ x ≠ 0}
def spin (x : Space d) := if c.ψ x ≠ 0 then c.p else c.core.spin x
def P (x : Space d) (v : Spinor) :=
  if x ∈ c.occupied then pauliProject (c.spin x) v else 0

def dominance : Prop :=
  ∀ v : Space d → Spinor, MemLp v 2 volume →
    c.core.gammaForm v ≤ ∫ x, (1 - c.ψ x ^ 2) * ‖c.P x (v x)‖ ^ 2

structure Valid : Prop where
  state : c.core.IsState
  unit : ‖c.p‖ = 1
  lip : ∃ K, LipschitzWith K c.ψ
  range : ∀ x, c.ψ x ∈ Set.Icc (0:ℝ) 1
  overlap : ∀ᵐ x ∂volume, x ∈ c.core.occupied → c.ψ x ≠ 0 → c.core.spin x = c.p
  bound : c.dominance

def IsCell (s : ℝ) : Prop :=
  c.Valid ∧ ∃ K : Set (Space d), IsCompact K ∧ K ⊆ Variation.cube d.toNat s ∧
    (∀ᵐ x ∂volume, x ∉ K → x ∉ c.core.occupied) ∧ ∀ x ∉ K, c.ψ x = wall x

/-- The kinetic energy of the cut-off sea includes its gradient term.
The bulk energy density of the uncut sea is κρ* − a. -/
def rho (x : Space d) := c.core.rho x + rhoStarConst d * c.ψ x ^ 2
def kineticAt (x : Space d) :=
  c.core.kineticAt x + rhoStarConst d * ‖fderiv ℝ c.ψ x‖ ^ 2 +
    (kappaConst d * rhoStarConst d - aCost d) * c.ψ x ^ 2
def energyIn (Q : Set (Space d)) :=
  ∫ x in Q, c.kineticAt x - kappaConst d * c.rho x +
    aCost d * c.occupied.indicator (fun _ => 1) x
def price (s : ℝ) := c.energyIn (Variation.cube d.toNat s) / (2*s)^(d.toNat - 1)
end Layer

def cellPrices (d : Dim) : Set ℝ :=
  {r | ∃ (c : Layer d) (s : ℝ), 1 ≤ s ∧ c.IsCell s ∧ c.price s = r}
def sigma (d : Dim) := sInf (cellPrices d)
def surfaceTerm (d : Dim) := sigma d * area d

end RoundResults

namespace RoundResults

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Period Spinor Torus Field Geometry Ground Operators Sites Occupation
  Sample support axis phase density project gram RankOne clusterProbability Direction)
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

def dropBall (d : Dim) (j : ℕ) (y : Space d) :=
  Metric.ball y (stretch d j * radius d)
def discrepancy (F : Tuple d j) (A : Set (Space d)) : ℝ :=
  ∫ x, |density F x - A.indicator (fun _ => rhoStarConst d) x|

def Shape (F : Tuple d j) (ζ : ℝ) : Prop :=
  ∃ y : Space d,
    HubbardRegion.support (whole d) F ⊆ Metric.ball y ((1+ζ) * (stretch d j * radius d)) ∧
    discrepancy F (dropBall d j y) ≤ ζ * j ∧
    volume (symmDiff (phase F) (dropBall d j y)) ≤ ENNReal.ofReal (ζ * j)

def TwoTerms (d : Dim) := Tendsto (normalized d) atTop (𝓝 (surfaceTerm d))

/-- Theorem 1.1. Convergence of the energy and three simultaneous shape
conclusions, with one center per minimizing tuple. -/
def RoundTheorem (d : Dim) : Prop :=
  0 < sigma d ∧ TwoTerms d ∧ ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j : ℕ in atTop,
    ∀ F : Tuple d j, Minimizes (whole d) F → Shape F ζ

def side (s : Sample) : Period :=
  ⟨s.L, by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne s.L))⟩

/-- Images of Euclidean balls in the quotient. The ambient product
metric on a tuple of circles would give cubes. -/
def torusBall (s : Sample) (y : Space d) (r : ℝ) :=
  (periodic d (side s)).cover '' Metric.ball y r

def sitePoint (d : Dim) (s : Sample) (x : Sites d s) : Torus d (side s) :=
  fun i => ((x i).val : ℝ)

open Classical in
def numberIn (d : Dim) (s : Sample) (X : Finset (Sites d s)) (B : Set (Torus d (side s))) : ℝ :=
  ((X.filter (fun x => sitePoint d s x ∈ B)).card : ℝ)

def Good (d : Dim) (s : Sample) (j : ℕ) (ζ : ℝ) (X : Finset (Sites d s)) : Prop :=
  let r := stretch d j * radius d * s.R d
  X.card = j ∧ ∃ y : Space d,
    (∀ x ∈ X, sitePoint d s x ∈ torusBall s y ((1+ζ) * r)) ∧
    ∀ (z : Space d) (t : ℝ), 0 < t →
      |numberIn d s X (torusBall s z t) - rhoStarConst d / s.R d ^ d.toNat *
        ((periodic d (side s)).vol.real (torusBall s y r ∩ torusBall s z t))| ≤ ζ * j

open Classical in
def ballProbability (d : Dim) (s : Sample) (j : ℕ) (ζ : ℝ) (ρ : Operators d s) : ℝ :=
  ∑ S : Occupation d s, if NoDouble S ∧ Good d s j ζ (emptySites S) then basisProb ρ S else 0

def ProjectedDrop (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    j ≤ torusSites d s.L → ∀ ρ : Operators d s,
      IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ →
      1 - ζ ≤ ballProbability d s j ζ ρ

def HubbardDrop (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    (torusSites d s.L : ℝ) ≤ ε * s.U ^ 2 / s.R d ^ 2 →
    ∀ ρ : Operators d s, Ground .hubbard d j s ρ →
      1 - ζ ≤ ballProbability d s j ζ ρ

/-- The same constant is a witness for all three parts of the earlier
size theorem and for the position bounds. -/
def SizeConstant (d : Dim) (C : ℝ) : Prop :=
  0 < C ∧ ContinuumSize d C ∧
    ∀ j : ℕ, 1 ≤ j → ∀ ζ : ℝ, 0 < ζ → ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧
      ProjectedSize d C j ζ R₀ ε ∧ HubbardSize d C j ζ R₀ ε

/-- Theorem 1.2. First choose the accuracy ζ > 0, then j sufficiently large,
then the two thresholds. The volume condition applies only to the Hubbard model. -/
def HolesTheorem (d : Dim) : Prop :=
  SizeResult d ∧ ∀ C : ℝ, SizeConstant d C → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ j : ℕ in atTop,
    ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧
      ProjectedDrop d C j ζ R₀ ε ∧ HubbardDrop d C j ζ R₀ ε

def FixedIncrement (d : Dim) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Tendsto (fun j : ℕ => energyAt d (j+k) - energyAt d j) atTop (𝓝 (kappaConst d * k))

def UniformMerger (d : Dim) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    ∀ k : ℕ, ζ * j ≤ (k : ℝ) → k ≤ j →
      |energyAt d j + energyAt d k - energyAt d (j+k) -
        surfaceTerm d * (surfaceScale d j + surfaceScale d k - surfaceScale d (j+k))| ≤
        ε * surfaceScale d j

end RoundResults

namespace RoundResults
open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open HubbardRegion (Space Period Spinor Torus Field Geometry Ground Operators Sites Occupation
  Sample support axis phase density project gram RankOne clusterProbability Direction)
open scoped ENNReal InnerProductSpace ContDiff
variable {d : Dim}

local instance geom_two : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1

def Profile (d : Dim) (E : Set (Space d)) : Prop :=
  MeasurableSet E ∧ volume E = ENNReal.ofReal (rhoStarConst d)⁻¹ ∧ Variation.perimeter E ≠ ⊤

/-- Isoperimetry and uniqueness up to translation, only at the prescribed volume.
The perimeter here and throughout is total variation of the indicator. -/
def Isoperimetry (d : Dim) : Prop :=
  ∀ E : Set (Space d), Profile d E →
    area d ≤ (Variation.perimeter E).toReal ∧
    ((Variation.perimeter E).toReal = area d →
      ∃ y : Space d, E =ᵐ[volume] Metric.ball y (radius d))

/-- The perimeter measure is determined by the total variations on open
sets. De Giorgi's structure theorem identifies it with surface measure on
the reduced boundary. -/
def PerimeterMeasure (E : Set (Space d)) (β : Measure (Space d)) : Prop :=
  IsFiniteMeasure β ∧ β Set.univ = Variation.perimeter E ∧
    ∀ U : Set (Space d), IsOpen U →
      β U = ⨆ φ : {φ : Space d → Space d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1},
          ENNReal.ofReal (∫ x in E, Variation.divergence φ.1 x)

abbrev Axes (d : Dim) := Space d ≃ₗᵢ[ℝ] Space d

def box (x : Space d) (U : Axes d) (s : ℝ) :=
  {y | ∀ i, |U.symm (y-x) i| < s}

def half (x : Space d) (U : Axes d) :=
  {y | U.symm (y-x) (firstAxis d) < 0}

/-- Tangent half-spaces and perimeter densities of oriented cubes. -/
def Tangent (E : Set (Space d)) (β : Measure (Space d)) (x : Space d) : Prop :=
  ∃ U : Axes d,
    Tendsto (fun s => volume.real (box x U s ∩ symmDiff E (half x U)) / s ^ d.toNat)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => β.real (box x U s) / s ^ (d.toNat - 1))
      (𝓝[>] 0) (𝓝 (2 ^ (d.toNat - 1)))

/-- The tangent and density conclusions of De Giorgi's theorem for sets
of finite perimeter at the prescribed volume. -/
def DeGiorgi (d : Dim) : Prop :=
  ∀ E, Profile d E → ∀ β, PerimeterMeasure E β → ∀ᵐ x ∂β, Tangent E β x

end RoundResults

namespace RoundResults
open HubbardCoexistence

/-- Theorem 1.1 for d = 2 or 3, given sharp isoperimetry with rigidity,
and the De Giorgi
tangent and density conclusions. The three shape estimates use one center. -/
theorem theorem_1_1 (d : Dim) (iso : Isoperimetry d) (hg : DeGiorgi d) :
    RoundTheorem d := by
  sorry

/-- Theorem 1.2 for d = 2 or 3 under the same geometric hypotheses.
For each sufficiently large j the thresholds can depend on j.
Only the Hubbard model requires the extra volume restriction. -/
theorem theorem_1_2 (d : Dim) (iso : Isoperimetry d) (hg : DeGiorgi d) :
    HolesTheorem d := by
  sorry

/-- Corollary 1.3 in dimensions two and three. The fixed increment
limit for each positive integer k needs no geometric input. The uniform
estimate for integer counts ζj ≤ k ≤ j with fixed 0 < ζ < 1 uses sharp
isoperimetry with rigidity and De Giorgi tangency with density. -/
theorem corollary_1_3 (d : Dim) :
    FixedIncrement d ∧ (Isoperimetry d → DeGiorgi d → UniformMerger d) := by
  sorry

end RoundResults
