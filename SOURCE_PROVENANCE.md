# Source and Dependency Provenance (`goldbach-small-summand-palomar`, v1)

| Role | Repository | Commit |
| --- | --- | --- |
| Authoritative substantive Lean source | `shaikidris/goldbach-small-summand-palomar` | Branch `v1-unconditional` (`1,505` local `.lean` files) |
| Earlier staged v1 implementation (matching pre-pin verified proof modules) | `shaikidris/goldbach-small-summand-palomar` (`v1-unconditional`) | `cbd52065f9e443ba28b5aba564e045c328fe1ee9` |
| Earlier manuscript editions | [Zenodo v1.0](https://doi.org/10.5281/zenodo.24682554) and [Zenodo v1.1](https://doi.org/10.5281/zenodo.24746794) | Earlier editions prior to the 12 December extensions |
| Strengthened manuscript | Author's manuscript of 12 December 2026 | `8bf47d98d82795d993d5072adc6066e53eca9d4f` (SHA-256 `a9b68389eeb77390039647c6e620f2c114f0b2b7c1fd2f44763c50a1723150bb`) |
| Trusted Challenge dependency | `leanprover-community/mathlib4` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Solution analytic dependency | `AlexKontorovich/PrimeNumberTheoremAnd` | `2c476fa6441c607096d93c8fc7ac0a227a655dae` |
| Solution critical-line dependency (module port) | `shaikidris/grh-compact-module` (port of `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0) | `64fc79cabad35b89e913a49e1a8de11bb5ed5766` |

- All `29` shared constants (`22` definitions plus auxiliary abstractions) live verbatim in `Goldbach/Definitions.lean` in the exact order and body of `Challenge.lean` (`0` mismatches verified before export; `"definition_names": []`). Eight legacy definitions in `Challenge.lean` are preserved verbatim for shared-definition alignment and are not referenced by the four selected v1 theorems.
- Three v1 assembly modules (`Goldbach/PowerCutoffRangeGRH.lean`, `Goldbach/TheoremTwoElementaryGRH.lean`, `Goldbach/V1BundleGRH.lean`) extend Theorem 1 to `2/3 < θ < 1`, `1/3 < η < min(θ, 3/4)` plus the existential `1/3 + ε(X)` corollary, extend the elementary `θ/4` branch of Theorem 2 to `1/2 < θ ≤ 1`, and prove Proposition C.1 (including the explicit boundedness proof `hM_bdd` at `Goldbach/TheoremTwoElementaryGRH.lean:771–780`).
- Non-inherited supporting manifest entries (`PrimeCert`, `leancert`, `checkdecls`, `LeanArchitect`) are pinned in `lake-manifest.json` alongside `PrimeNumberTheoremAnd` and `GRH`.
- `SubmissionAudit.lean` is a separate local target for checking axioms; it is not imported by `Challenge.lean` or `Solution.lean`.
