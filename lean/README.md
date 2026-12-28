<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator matched the statements.**

All three main results are proved given the cited geometric theorems listed below. There are no custom Lean axioms. The first part of Corollary 1.3 needs no geometric hypothesis.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel accepted the proofs | passed |
| nanoda | An independent kernel accepted the exported proofs of the three main results | passed |
| Comparator | The three main results match the Lean statements in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_round-hole-drops-hubbard-model/
<!-- LIVE-LINKS-END -->

# Strong Enough Repulsion Makes Large Drops of Holes Round in the Square and Cubic Hubbard Models

Theorem numbers as in version 1 of the paper.

All three main results have Lean proofs. Theorems 1.1 and 1.2 and part (ii) of Corollary 1.3 use two explicit inputs from published theorems. These are sharp isoperimetry with rigidity and De Giorgi’s tangent half-space and perimeter density theorem. The proofs of these external results are not formalized in Lean. Part (i) of the corollary is proved with no external inputs.

Dave Goel, [version 1](https://doi.org/10.5281/zenodo.25589816).

Take d = 2 or 3, unit hopping, U > 0 and a common even side L ≥ 4 in each torus direction. The projected t-J Hamiltonian is projected hopping minus J times the sum of singlet projectors over unordered nearest-neighbor bonds, with J = 4/U.

For fixed j ≥ 1 the continuum energy e_j is the infimum over tuples of j orthonormal H¹ spinors of pointwise rank at most one almost everywhere. Competitors in the infimum have finite occupied volume and integrable kinetic density. The energy charges squared derivatives in their common line, α_d times the squared transverse derivatives and a times the occupied volume. The transverse weight is α_d = (1−γ_d)/(1+γ_d), where γ₂ = 1−2/π and γ₃ is the unit-cube integral of 2 sin²(2πt₁) divided by the sum over i of 4 sin²(πtᵢ).

The positive constant a is the limit per site of the maximum singlet-projector sum on even tori with one electron per site. Each unordered nearest-neighbor bond contributes 1/4 minus the spin dot product, with spin 1/2 and unit exchange. For one spin channel and dispersion |q|², let A = τ_d/(2π)^d where τ_d is the volume of the unit ball. Then κ = (a(1+d/2)/A)^(2/(d+2)) and ρ* = A κ^(d/2).

B is the centered ball of volume 1/ρ*. Over cells of Section 4.1 in (−s,s)^d with s ≥ 1, σ is the infimum of the integral of kinetic density minus κ times the density plus a times the occupied-set indicator, divided by (2s)^(d−1).

## Compared results

### Theorem 1.1 · `RoundResults.theorem_1_1`

For d = 2, 3, e_j is the infimum over finite-energy admissible tuples. The surface tension σ is positive. As j grows, (e_j − κj)/j^(1−1/d) tends to σ times the perimeter of the ball B of volume 1/ρ*. For every ζ > 0 and all sufficiently large j, one translate of j^(1/d)B works for all three estimates for any given minimizer. Its concentric enlargement by 1+ζ contains the essential support. The L¹ error of the density from ρ* times the ball indicator and the volume of the symmetric difference of the positive set with the ball are each at most ζj.

### Theorem 1.2 · `RoundResults.theorem_1_2`

For d = 2, 3, unit hopping, U > 0 and the same even side L ≥ 4 in each lattice direction, put R = (U/4)^(1/(d+2)). There is a positive C satisfying the continuum support and volume estimates, equality of costs at sufficiently large periodic side and the two lattice clustering estimates of the earlier size theorem. The result holds for every such C. For each ζ > 0 and all j ≥ j₀(C, ζ) there are positive thresholds R₀ and ε depending on C, ζ and j. Suppose R ≥ R₀ and L ≥ C j^(1/d) R. Torus balls are the images of Euclidean balls and the torus has volume L^d. With probability at least 1−ζ there is a torus ball B₀ of radius R times the radius of the Euclidean ball of volume j/ρ*. Its enlargement by 1+ζ contains all j holes. Simultaneously for every open torus ball A of positive radius, the hole count in A differs from ρ* times the volume of B₀ ∩ A divided by R^d by at most ζj. In the projected t-J model with J = 4/U the estimate holds for j ≤ L^d in any j-hole state whose energy expectation is at most the t-J ground energy plus ε/R². For Hubbard ground states with j ≤ L^d, L^d−j electrons and L^d ≤ εU²/R² the joint event of these estimates and no double occupancy has probability at least 1−ζ.

### Corollary 1.3 · `RoundResults.corollary_1_3`

For d = 2, 3 and fixed integer k ≥ 1, e_(j+k) − e_j tends to κk. This fixed-increment conclusion requires no geometric input. The uniform estimate below uses both geometric hypotheses. Writing p = 1−1/d, for fixed 0 < ζ < 1 and integers k with ζj ≤ k ≤ j the difference e_j + e_k − e_(j+k) is σ times the perimeter of B times (j^p + k^p − (j+k)^p), with error o(j^p) uniform in k.

## Hypotheses and coverage

Theorems 1.1 and 1.2 and the uniform estimate in Corollary 1.3 take two geometric hypotheses. Both are restricted to measurable sets of finite perimeter and volume 1/ρ*.

- `Isoperimetry` gives the sharp perimeter lower bound and equality only for a translate of B up to null sets.
- `DeGiorgi` gives approximation by a half-space and the corresponding density in oriented cubes at almost every point for the perimeter measure.

See [Maggi, Chapters 12, 14 and 15](https://doi.org/10.1017/CBO9781139108133). The proof constructs the perimeter measure and proves the relative inequality on cubes. The model enters the geometric hypotheses only through the prescribed volume 1/ρ*, determined by the lattice exchange density.

The [claim map](CLAIM_MAP.tsv) also lists ten lemmas and three propositions. Twelve of these supporting results require no outside hypotheses. Proposition 5.2 uses `DeGiorgi`. The comparison is limited to the three main results. It excludes remarks, decimal approximations and physical interpretations. The earlier lattice energy limit and minimizer existence are library results outside this comparison. The library also proves the sharper bound (1.6) from Remark 4.2. For this bound alone, it assumes the two-term asymptotics of the first Dirichlet Riesz mean on the unit-volume ball in addition to the geometric inputs. This gives an upper bound for σ, with no claim of equality or optimality of the flat interface. The [guide](WHAT_TO_READ.md) explains the proofs and references.

The solution uses Lean’s three standard kernel axioms and declares no custom axioms. No computer calculation is taken as an assumption.

## Verification

Allow about 7 GiB of memory for a single large module check, including the Mathlib environment. Parallel builds and the full comparison can use more.

With Elan and Git installed, run these commands from the Lean project directory.

```bash
bash scripts/check.sh
lake env lean PrintAxioms.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

[RegistryChallenge.lean](RegistryChallenge.lean) has three intentionally open theorem bodies for comparison. [RegistrySolution.lean](RegistrySolution.lean) imports the independent proofs. No library module imports the challenge. The proof of the identification between the cell problems is in [the paper statements](RoundDrop/Paper/Statements.lean).

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean work and documentation. See [LICENSE](../LICENSE). Earlier material and third-party code retain their existing grants.

Files and portions identified in [NOTICE](../NOTICE) from revisions 595efa3b and 352255de retain their Apache-2.0 terms.
