# Strong Enough Repulsion Makes Large Drops of Holes Round in the Square and Cubic Hubbard Models

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/DDDKB.NSDQW  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25589815

## Abstract

Take j electrons out of an antiferromagnetic insulator with a strong repulsion U, in the Hubbard model with nearest neighbor hops on the square or the simple cubic lattice (d = 2 or 3). For fixed j and U → ∞ it is known that the empty sites, called holes, gather in one connected region, where the spins of neighbors become parallel. Earlier work in physics assumed that such a region is round. We prove this for large drops: with lengths in units of (U/4)^(1/(d+2)), the region in the limit U → ∞ at fixed j, scaled by j^(-1/d) and translated appropriately, converges to a ball as j → ∞, although the electrons move on a lattice. For large j, for U that is large depending on j, and on sufficiently large even tori, all j holes lie in a ball with a probability close to one, and they fill it with a constant density, up to a small fraction of them. For the Hubbard model we prove this when the number of sites is also at most a small multiple (depending on j) of U^(2(d+1)/(d+2)). This is not a statement at a fixed U in the thermodynamic limit. We also find the energy of the drop relative to half filling, without the trivial part j(U/2 - 2d). In the limit U → ∞ at fixed j, on tori with a side that is large compared with U^(1/(d+2)), and in units of (U/4)^(-2/(d+2)), it is κ_d j + σ_d |∂B_*| j^(1-1/d) + o(j^(1-1/d)) as j → ∞. The first term belongs to the volume, and the second one to the surface of the ball j^(1/d) B_*, where B_* is a ball of a fixed size, with a surface tension σ_d > 0. So the energy to add one hole to a large drop tends to κ_d, and two large drops that merge set free the energy of the surface that disappears. The same holds for the t-J model at small J. We do not exclude that the direction of the spins turns slowly over the whole drop, because this would cost less than the surface energy.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_round-hole-drops-hubbard-model/tree/main/lean

Lean 4 (`v4.35.0`) checked proofs of all three main results of version 1 compared against `lean/RegistryChallenge.lean` via `lake comparator`, and `nanoda` independently verified the exported proofs. Part (i) of Corollary 1.3 (the fixed-increment energy limit) requires no outside hypotheses. Theorems 1.1 and 1.2 and the uniform binding estimate in Corollary 1.3 take two cited published geometric theorems on sets of finite perimeter (sharp isoperimetry with rigidity and De Giorgi's tangent half-space and perimeter density theorem, [Maggi, Chapters 12, 14 and 15](https://doi.org/10.1017/CBO9781139108133)) as explicit theorem hypotheses (assumed rather than proved in this package). There are no custom axioms (only Lean's three standard axioms). Details are in [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv).

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_round-hole-drops-hubbard-model/

## Contents

- `paper/round_hole_drops_hubbard_model_v2.pdf`: the paper (v2, 21 pages).
- `paper/round_hole_drops_hubbard_model_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `THIRD_PARTY/Apache-2.0.txt`: repository license, source/upstream notices, and prior-grant license text.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 proofs and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Earlier grants for identified reused material from revisions `595efa3b` and `352255de` and third-party excerpts (Apache-2.0, full text in [`THIRD_PARTY/Apache-2.0.txt`](THIRD_PARTY/Apache-2.0.txt)) and connected-region material from revision `f82d1fe3` remain in force; see [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round-hole-drops-hubbard-model/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_round-hole-drops-hubbard-model/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (1,735 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 09:14:02 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 09:14 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round-hole-drops-hubbard-model/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_round-hole-drops-hubbard-model/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 06:00:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_round-hole-drops-hubbard-model/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_round-hole-drops-hubbard-model/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 13:35:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982007** (`2026-12-28 13:51:37 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
