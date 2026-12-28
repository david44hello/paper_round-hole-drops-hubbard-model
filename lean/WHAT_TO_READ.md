# Reading the Lean proofs

Strong Enough Repulsion Makes Large Drops of Holes Round in the Square and Cubic Hubbard Models

Dave Goel · [Version 1 of the paper](https://doi.org/10.5281/zenodo.25589816)

## Where to start

[RegistryChallenge.lean](RegistryChallenge.lean) states Theorems 1.1 and 1.2 and Corollary 1.3 in the namespace `RoundResults`. It imports only Mathlib. [RegistrySolution.lean](RegistrySolution.lean) imports the proofs from [the paper statements](RoundDrop/Paper/Statements.lean). That file proves equality of the two cell infima by transporting every admissible layer and preserving its price in both directions. The library supplies the relative inequality on cubes and the construction of the perimeter measure. [Proofs.lean](RoundDrop/Proofs.lean) gives the results in the working notation `RoundDrop`. The [claim map](CLAIM_MAP.tsv) gives the declaration of each numbered theorem, corollary, proposition and lemma.

Take d = 2 or 3, unit hopping, U > 0 and a common even side L ≥ 4 in each torus direction. The projected t-J Hamiltonian is projected hopping minus J times the sum of singlet projectors over unordered nearest-neighbor bonds, with J = 4/U.

For fixed j ≥ 1 the continuum energy e_j is the infimum over tuples of j orthonormal H¹ spinors of pointwise rank at most one almost everywhere. Competitors in the infimum have finite occupied volume and integrable kinetic density. The energy charges squared derivatives in their common line, α_d times the squared transverse derivatives and a times the occupied volume. The transverse weight is α_d = (1−γ_d)/(1+γ_d), where γ₂ = 1−2/π and γ₃ is the unit-cube integral of 2 sin²(2πt₁) divided by the sum over i of 4 sin²(πtᵢ).

The positive constant a is the limit per site of the maximum singlet-projector sum on even tori with one electron per site. Each unordered nearest-neighbor bond contributes 1/4 minus the spin dot product, with spin 1/2 and unit exchange. For one spin channel and dispersion |q|², let A = τ_d/(2π)^d where τ_d is the volume of the unit ball. Then κ = (a(1+d/2)/A)^(2/(d+2)) and ρ* = A κ^(d/2).

B is the centered ball of volume 1/ρ*. Over cells of Section 4.1 in (−s,s)^d with s ≥ 1, σ is the infimum of the integral of kinetic density minus κ times the density plus a times the occupied-set indicator, divided by (2s)^(d−1).

Each minimizer is a tuple of fields and weak derivatives. The real-valued continuum infimum discards competitors with infinite occupied volume. The common projection vanishes on the zero set. The density and gradient estimates refer to almost-everywhere representatives. The finite weighted H¹ sum ensures almost-everywhere summability of the orbital densities and kinetic terms. The layer cutoff is Lipschitz, hence differentiable almost everywhere. Values on the exceptional null sets leave the energy integrals unchanged. The library result `RoundDrop.attainment`, outside the comparison, supplies minimizers for positive j. [LatticeExample](RoundDrop/LatticeExample.lean) proves that the size and volume restrictions can be met together with actual states in both sectors and that the reference ball is a nonempty example at the prescribed volume with finite perimeter. It does not prove the two universal geometric hypotheses. The size theorem is part of the conclusion in Theorem 1.2. Its thresholds for R and the energy tolerance may depend on j. There is no assertion of a fixed center or a uniform threshold in j.

The comments above the three compared results identify their external hypotheses. Theorem 1.2 refers back to Theorem 1.1 for both geometric inputs. Other comments in the library summarize the arguments and may omit hypotheses. What is proved is the Lean statement below the comment.

## How the checks work

The [verification commands](README.md#verification) build the library and check the axioms used by the declarations in the claim map. [PrintAxioms.lean](PrintAxioms.lean) displays the types and axioms of the three main results. Comparator matches the proved declarations with the independently stated targets. Lean and nanoda check the exported proofs. To compare the mathematics with the paper, read the definitions used by each target, including the conditions inside `HolesTheorem` and the two parts of Corollary 1.3.

## Geometric inputs

Theorems 1.1 and 1.2 and the uniform estimate in Corollary 1.3 take two geometric hypotheses. Both are restricted to measurable sets of finite perimeter and volume 1/ρ*.

- `Isoperimetry` gives the sharp perimeter lower bound and equality only for a translate of B up to null sets.
- `DeGiorgi` gives approximation by a half-space and the corresponding density in oriented cubes at almost every point for the perimeter measure.

See [Maggi, Chapters 12, 14 and 15](https://doi.org/10.1017/CBO9781139108133). The proof constructs the perimeter measure and proves the relative inequality on cubes. The model enters the geometric hypotheses only through the prescribed volume 1/ρ*, determined by the lattice exchange density.

Both external geometric results are hypotheses. Their proofs are not formalized in Lean.

The perimeter on an open set is the supremum of integrals of divergences over the phase, using compactly supported C¹ test fields in that open set of norm at most one. [VariationMeasure](RoundDrop/VariationMeasure.lean) constructs a finite measure with exactly these values. The proof splits tests over a two-set open cover and extends an additive content on compact sets. The classical identification with Hausdorff measure on the reduced boundary explains the notation of Proposition 5.2. Lean proves the domination statement for the variation measure. It does not separately prove this classical identification. Likewise the area of the ball is its perimeter.

For an open cube Q of half side s, [Perimeter](RoundDrop/Perimeter.lean) bounds the smaller of the two phase volumes by K times s times the perimeter measure of Q. Testing the divergence along a segment controls the volume crossing the interface under translation. Integrating over translations bounds the product of the two volumes. For background see [Ambrosio, Bourgain, Brezis and Figalli, Section 2](https://doi.org/10.1002/cpa.21620).

The De Giorgi input uses the half-space limit in volume and the density from convergence of the rescaled perimeter measures to planar measure. In coordinates with first axis the outer normal, the cross section of the unit half-side cube has measure 2^(d−1), and its relative boundary has zero planar measure. This gives the density normalization in `Tangent`. Lean takes the half-space approximation and this density limit as hypotheses. The localization of the energy and the lower bound relating its signed limit to this measure are proved here.

## Argument

1. [DefectBounds](RoundDrop/DefectBounds.lean), [Foundations](RoundDrop/Foundations.lean) and [Rigidity](RoundDrop/Rigidity.lean) treat the three defects, the local energy identity and local rigidity. The Fourier convention in the code uses cycles, so physical momentum is 2π times frequency. The unrestricted sea form uses the L² transform.
2. [SlowProof](RoundDrop/SlowProof.lean) gives the aligned sea on a locally finite Lipschitz quadratic partition of unity with ∑θₖ² = 1. [ChannelBound](RoundDrop/ChannelBound.lean) proves the contraction on all L² test spinors and identifies its values on the compactly supported continuous tests. [Joined](RoundDrop/Joined.lean) uses a different construction for Lemma 3.2. It smooths the magnetization, projects the old orbitals, and turns a clipped spinor relative to the exterior direction. A separated set of candidate directions bounds the exceptional cap. The shell estimates charge changes of phase and derivatives directly to the defects. The compact part is diagonalized and the exterior sea stays separate.
3. [FacesPresent](RoundDrop/FacesPresent.lean) constructs trial states along polytope faces. [CompletedFaces](RoundDrop/CompletedFaces.lean) handles completed windows. The linear wall, positivity estimate and recovery give Lemma 4.1 and Proposition 6.1. Joining and completion give Proposition 4.3.
4. [SeaError](RoundDrop/SeaError.lean) controls the localization error. [Extraction](RoundDrop/Extraction.lean) and [Blowup](RoundDrop/Blowup.lean) give compactness and signed domination on the stated geometric inputs. Proposition 5.2 records a translated subsequence. The extraction step allows centers fixed in advance subject to confinement. Sharp isoperimetry and the support estimate then give Theorem 1.1, with the same center in all three estimates.
5. [VariationalFamily](RoundDrop/VariationalFamily.lean) realizes the ordered variational levels. The variational bounds and Fermi-level limit give the fixed increment in [Verified](RoundDrop/Verified.lean). The energy expansion gives the merger estimate uniformly for comparable counts. Indices of the levels start at zero, and the shift in the level limit ranges over every fixed integer.
6. [ContinuumCAR](RoundDrop/ContinuumCAR.lean) proves Lemma 7.2 for Hilbert-valued antisymmetric waves over σ-finite spaces. The lattice proof uses a finite realization of the anticommutation argument. [PositionsLarge](RoundDrop/PositionsLarge.lean) completes the transfer to the two lattice models. The ball may depend on the measured configuration. The bound is simultaneous over all test balls.

## Additional estimates

[The spectral completeness proof](RoundDrop/SpectralFull.lean) identifies all eigenspaces, proves that the levels tend to infinity and establishes Parseval identities for mass and energy on the form domain.

The library also proves the sharper bound (1.6) from Remark 4.2. For this bound alone, it assumes the two-term asymptotics of the first Dirichlet Riesz mean on the unit-volume ball in addition to the geometric inputs. This gives an upper bound for σ, with no claim of equality or optimality of the flat interface. The [supplementary proof](RoundDrop/DirichletBound.lean) uses a different argument from the paper. It embeds nearly optimal smooth Dirichlet orbitals in a ball into a single spin line. Secant slopes of the Riesz mean at the Fermi energy control the number of these orbitals. Theorem 1.1 then identifies the surface coefficient. The additional input is [Frank and Larson, 2020](https://doi.org/10.1515/crelle-2019-0019), specialized to the ball, order one, as `OptimalBalls.FrankLarsonBall 1 d.toNat`. The constants for d = 2 and d = 3 are proved in [FlatBulk](RoundDrop/FlatBulk.lean).

## Earlier results and credits

The earlier continuum and lattice theorems of Dave Goel are supplied as proofs. The library supplies the compactness, minimizer and size results of [the connected-region paper](https://doi.org/10.5281/zenodo.25587910) and estimates from [the light-doping paper](https://doi.org/10.5281/zenodo.25587402). The perimeter definitions, polytope approximation and Fourier estimates also use [the Dirichlet shape problem](https://doi.org/10.5281/zenodo.25588726). See [NOTICE](../NOTICE) for source paths and credits, including work of Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi and Amélie Loher and Sobolev arguments from [openai/math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2). Mathlib supplies the Hilbert space, measure, differentiation, Fourier and compactness tools. The library proves its limits analytically and assumes no numerical computation.

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean work and documentation. See [LICENSE](../LICENSE). Earlier material and third-party code retain the grants listed in [NOTICE](../NOTICE).
