# Goldbach Representations with a Small Prime Summand — Unconditional v1 (Lean 4)

Unconditional Lean 4 formalization of the main theorems of:

> Idris Ali Shaik, *Goldbach representations with a summand at most $X^{0.37+\varepsilon}$ for almost all even integers in $(X, X + X^{3/4}]$* ([Zenodo 10.5281/zenodo.24682554](https://doi.org/10.5281/zenodo.24682554); updated draft `goldbach-small-summand/DRAFT.md`, commit `8bf47d98d82795d993d5072adc6066e53eca9d4f`, SHA-256 `a9b68389eeb77390039647c6e620f2c114f0b2b7c1fd2f44763c50a1723150bb`).

## Selected Declarations (`comparator.json`)

| Declaration | Manuscript Coverage | Axioms |
| --- | --- | --- |
| `Goldbach.theorem_1_power_cutoff_asymptotic` | Theorem 1 (strengthened): unconditional pair-moment limit `M(X; ⌊X^η⌋) → C`, vanishing exceptional fraction `E(X; ⌊X^η⌋) / X^θ → 0`, and `L²` convergence to `singularSeries` for all `2/3 < θ < 1` and `1/3 < η < min(θ, 3/4)` (beating `0.37` down to `1/3`), plus the approaching-limit `1/3 + ε(X)` corollary | `propext`, `Classical.choice`, `Quot.sound` |
| `Goldbach.theorem_1_zero_density_open_range_margin` | Appendix A / D (completely non-GRH): full open-range `η > 37/100` zero-density exponent margin `n + m < 2(1 - s)` across all `s ∈ [1/2, 1)` and `ν ∈ [z, 63/200]` (both large-length `ν ≥ 1/50` envelope and small-length `z ≤ ν < 1/50` finite-power regime), verified by pure kernel `decide` | `propext`, `Classical.choice`, `Quot.sound` |
| `Goldbach.theorem_2_logarithmic_cutoff_and_density_one_criterion` | Theorem 2 (elementary `θ/4` branch across all `1/2 < θ ≤ 1`) + Proposition C.1: for all `h/(log X · log log X) → ∞`, `h ≤ (log X)²`, and `0 ≤ t(X) = o(K_h / log X)`, lower represented fraction `≥ θ/4` (`3/16 = 18.75%` at `θ = 3/4`, `1/4 = 25%` at `θ = 1`) and `limsup M(X; h) ≤ 4 C / θ`; plus sharp `limsup M(X; h) ≤ C` forces `M(X; h) → C` and density one | `propext`, `Classical.choice`, `Quot.sound` |
| `Goldbach.proposition_3_critical_cutoff_and_obstruction` | Proposition 3: subcritical vanishing (`h = o(L log L)`), two-sided positive represented and unrepresented fractions at `h = ⌊c L log L⌋`, universal critical-cutoff positive miss and density-one necessity `H/(L log L) → ∞` for all `0 < θ ≤ 1`, and the adaptive `≤ C L` small-summand composite-complement obstruction | `propext`, `Classical.choice`, `Quot.sound` |

## Dependencies and Proof Strategy

- **Toolchain:** `leanprover/lean4:v4.35.0` (`1,505` local `.lean` files + `794` GRH modules).
- **Challenge surface:** `Challenge.lean` (`280` lines, `15165` bytes) imports `Mathlib` only (`"definition_names": []`, `4` deliberate theorem `sorry`s; definitions match `Goldbach/Definitions.lean` verbatim).
- **Solution dependencies:** `mathlib4@56a005855ea17e0b0958f73ec801ae140b0a1679`, `PrimeNumberTheoremAnd@2c476fa6441c607096d93c8fc7ac0a227a655dae`, and the Lean `v4.35.0` `module`-system port `shaikidris/grh-compact-module@64fc79cabad35b89e913a49e1a8de11bb5ed5766` of `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact`, Apache-2.0; original proof by Levent Alpöge with Claude). Analytic prime-window and short-interval prime supply inputs are discharged via `Main.LFunction_eq_zero_re` and `Main.riemannHypothesis`; `theorem_1_zero_density_open_range_margin` and the subcritical/obstruction clauses of `proposition_3_critical_cutoff_and_obstruction` do not invoke GRH.
- **Deferred to future v2:** The spectral Kuznetsov / Deshouillers–Iwaniec upgrade of Theorem 2 above `θ/4` to `(7θ - 2)/16` (`13/64` at `θ = 3/4`, `5/16` at `θ = 1`).

## Local Multi-Kernel Verification (`LOCAL_VERIFICATION.md`)

On the verified local candidate build (`11,424` Lake jobs, `0` `sorry` in `Solution` and all local proof modules, `0` `source_requirements` issues):

- `leanexport Challenge`: `68.367 MiB` (SHA-256 `a7a719145b4298fc220fd7af11509dd9d913321f01f06388a7c7670c76c0ff1f`), `65.8s`, `3.31 GiB` peak RSS.
- `leanexport Solution`: `5,054.994 MiB` (SHA-256 `f2c315dc519495f2d028cd716967ee1738dd72e9580c68c5c9c9f0cbfe9142a4`), `89m27s`, `7.29 GiB` peak RSS.
- `lake comparator` (Lean default kernel + exact statement/constant/axiom judge): `exit 0` (`Your solution is okay!`), `29m01s`, `6.61 GiB` peak RSS.
- `con-ron --verified --jobs=1`: `exit 0` (`212,769` declarations accepted), `5m28s`, `5.70 GiB` peak RSS.
- `leanchecker-paranoid --from-export`: `exit 0` (accepted), `31m43s`, `7.32 GiB` peak RSS.
- `nanoda_bin` (advisory): `exit 0` (accepted), `9m49s`, `7.16 GiB` peak RSS.

Hosted Linux `palomar-standard-v1` rehearsal (`32 GiB` RAM, `5.5 h` budget) and independent human review remain pending.
