# Source and Dependency Provenance (`goldbach-small-summand-palomar`, Unconditional v1)

| Role | Repository | Commit / Digest |
| --- | --- | --- |
| Authoritative substantive Lean source | `shaikidris/goldbach-small-summand-palomar` | Branch `v1-unconditional` (`1,505` `.lean` files) |
| Manuscript (Zenodo v1.0) | `https://doi.org/10.5281/zenodo.24682554` | v1.0 |
| Manuscript (updated Dec 12 draft) | Local `goldbach-small-summand/DRAFT.md` | `8bf47d98d82795d993d5072adc6066e53eca9d4f` (SHA-256 `a9b68389eeb77390039647c6e620f2c114f0b2b7c1fd2f44763c50a1723150bb`) |
| Trusted Challenge dependency | `leanprover-community/mathlib4` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Solution analytic dependency | `AlexKontorovich/PrimeNumberTheoremAnd` | `2c476fa6441c607096d93c8fc7ac0a227a655dae` |
| Solution critical-line dependency (module port) | `shaikidris/grh-compact-module` (port of `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0) | `64fc79cabad35b89e913a49e1a8de11bb5ed5766` |

- All `29` shared constants used in the four theorem statements live verbatim in `Goldbach/Definitions.lean` in the exact order and body of `Challenge.lean` (`0` mismatches verified before export; `"definition_names": []`).
- Three concise v1 assembly modules (`Goldbach/PowerCutoffRangeGRH.lean`, `Goldbach/TheoremTwoElementaryGRH.lean`, `Goldbach/V1BundleGRH.lean`) extend Theorem 1 to `2/3 < θ < 1`, `1/3 < η < min(θ, 3/4)` + `1/3 + ε(X)`, extend the squared-divisor majorant branch of Theorem 2 to `1/2 < θ ≤ 1` (`θ/4`), and prove Proposition C.1.
- `SubmissionAudit.lean` is retained as a local axiom audit target; it is not imported by `Challenge.lean` or `Solution.lean`.
