# Strong Enough Repulsion Makes Large Drops of Holes Round in the Square and Cubic Hubbard Models

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/DDDKB.NSDQW  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25589816  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25589815

## Abstract

Take j electrons out of an antiferromagnetic insulator with a strong repulsion U, in the Hubbard model with nearest neighbor hops on the square or the simple cubic lattice (d = 2 or 3). For fixed j and U → ∞ it is known that the empty sites, called holes, gather in one connected region, where the spins of neighbors become parallel. Earlier work in physics assumed that such a region is round. We prove this for large drops: with lengths in units of (U/4)^(1/(d+2)), the region in the limit U → ∞ at fixed j, scaled by j^(-1/d) and translated appropriately, converges to a ball as j → ∞, although the electrons move on a lattice. For large j, for U that is large depending on j, and on sufficiently large even tori, all j holes lie in a ball with a probability close to one, and they fill it with a constant density, up to a small fraction of them. For the Hubbard model we prove this when the number of sites is also at most a small multiple (depending on j) of U^(2(d+1)/(d+2)). This is not a statement at a fixed U in the thermodynamic limit. We also find the energy of the drop relative to half filling, without the trivial part j(U/2 - 2d). In the limit U → ∞ at fixed j, on tori with a side that is large compared with U^(1/(d+2)), and in units of (U/4)^(-2/(d+2)), it is κ_d j + σ_d |∂B_*| j^(1-1/d) + o(j^(1-1/d)) as j → ∞. The first term belongs to the volume, and the second one to the surface of the ball j^(1/d) B_*, where B_* is a ball of a fixed size, with a surface tension σ_d > 0. So the energy to add one hole to a large drop tends to κ_d, and two large drops that merge set free the energy of the surface that disappears. The same holds for the t-J model at small J. We do not exclude that the direction of the spins turns slowly over the whole drop, because this would cost less than the surface energy.

## Contents

- `paper/round_hole_drops_hubbard_model_v1.pdf`: the paper (v1, 21 pages).
- `paper/round_hole_drops_hubbard_model_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 06:00:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
