# Goldbach Small-Summand Representations — Palomar Release 1

Lean 4 formalization (`v4.35.0`) of **Theorem 1**, the **Prachar mean-square corollary**, and the **unconditional `0.3701` zero-density exponent certificate (Appendix D)** of:

> Idris Ali Shaik, *Goldbach representations with a summand at most $X^{0.37+\varepsilon}$ for almost all even integers in $(X, X + X^{3/4}]$* ([Zenodo 10.5281/zenodo.24682554](https://doi.org/10.5281/zenodo.24682554)).

## Selected Release-1 Declarations (`comparator.json`)

1. **`Goldbach.goldbachSmallSummand_asymptotic_of_windowAndU2`** (Root 1): Under `BackwardWindowMeanSquare θ η` and `ShortGowersU2Uniformity`, for every fixed `0 < θ ≤ 1` and `0 < η < θ`, on `I = (X, X + X^θ]` with `h = ⌊X^η⌋₊`:
   - `goldbachPairMoment X (X^θ) h → goldbachConst`;
   - `exceptionalEvenCount X (X^θ) h / X^θ → 0`;
   - `blockL2Sq X (X^θ) ((log X / K_h) * G(·; h) - singularSeries) → 0`.
2. **`Goldbach.goldbachSmallSummand_of_pracharMeanSquare`** (Root 2): Under `PracharMeanSquare` and `ShortGowersU2Uniformity`, discharges `BackwardWindowMeanSquare θ η` for every `0 < θ ≤ 1` and `1 - θ < η < θ` via unit-interval discretization, two-dyadic covering, prime-power removal, and `log q` vs `log X` comparison.
3. **`Goldbach.zeroDensityExponent_certifies_03701`** (Root 3): Unconditionally certifies the Appendix D zero-density exponent margin at `θ = 3/4`, `u = 62991/100000` (`η = 3701/10000`) via a 1,652-leaf binary bisection tree and 23 high-strip pieces verified by pure Lean kernel `decide` over unreduced integer fractions (`QFrac`, zero `native_decide`, zero `Float`).

## Scope & Exclusions

Release 1 covers ONLY the three declarations above. Secondary corollaries (almost-every-start `2/15`, Table 2 longer blocks, tiled shorter-block corollary, logarithmic `3/16` and `(27θ - 10)/66` bounds, modulo-105/15015 thresholds, `5/8` composite complements, polynomial multiplicity, and mod-`M` shift matching) are outside the Release-1 Comparator surface.

## Verification

- `Challenge.lean`: `Mathlib`-only imports, `0` definition holes, 3 renderable theorem docstrings.
- `Solution.lean` & `SubmissionAudit.lean`: `0` `sorry`, `0` `native_decide`, `0` `Lean.ofReduceBool`, standard axioms `{propext, Classical.choice, Quot.sound}` only.
- See `PROOF_DAG.md`, `formalization.yaml`, and `SOURCE_PROVENANCE.md` for full build and Colima/GitHub verification receipts.
