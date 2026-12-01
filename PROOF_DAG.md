# Goldbach Small-Summand Representations (Release 1): Proof Progress

Manuscript: `goldbach-small-summand/DRAFT.md` (`13b7cee` / `4aca920`).
Scope: **Release 1 formalizes Theorem 1, the Prachar corollary, and the unconditional `0.3701` zero-density certificate only** (3 declarations in `comparator.json`).

## Milestones

| Milestone | Status | Short comment |
| --- | --- | --- |
| P1-M0 — Contract & `Challenge.lean` freeze | Completed | `goldbach-small-summand-palomar` scaffolded on `v4.35.0` + `mathlib@56a00585` + `PNT+@2c476fa6`; `Challenge.lean` (`224` lines, `Mathlib` only, `0` definition holes) compiled cleanly (`2,708` jobs). |
| P1-M1 — Appendix B `U²` sieve comparison | Completed | Ported Paper 2's 21-file two-residue Selberg `λ²` sieve into `Goldbach/Sieve/` and proved `Goldbach/AppendixBSieve.lean` (`blockL2Sq_logGoldbach_sub_roughModel_small`). |
| P1-M2 — Singular series, Theorem 1 & Prachar root | Completed | `Goldbach/SingularSeries.lean`, `Goldbach/Theorem1Assembly.lean` (Root 1), and `Goldbach/PracharReduction.lean` (Root 2) all proved with `0` `sorry`, `0` `Lean.ofReduceBool`, and standard axioms only. |
| P1-M3 — Unconditional `0.3701` `ℚ` certificate | Completed | `Goldbach/RectangleSoundness.lean` & `Goldbach/Certificate03701.lean` (`1,652` bisection leaves + `23` high-strip pieces) verified by pure kernel `decide`; Root 3 depends only on `{propext, Classical.choice, Quot.sound}` (`0` `native_decide`, `0` warnings). |
| P1-M4 — Palomar verification & handoff | Completed (Mac + Colima) | On `bb084bb`: macOS build (`4,041` jobs), `audit_palomar_snapshot.py` (`0` errors, `Challenge.lean` 223 lines / 11,042 bytes, `3/3` docstrings), and Colima `palomar` Linux `aarch64` `lake comparator --paranoid` (all 6 kernels: `Lean paranoid`, `lean4lean` 72,824 decls, `nanoda`, `con-leche` 72,827 decls, `con-ron` 72,827 decls, Lean default kernel: `"Your solution is okay!"`) all passed. Hosted GitHub `renderer-guard.yml` + `full-rehearsal.yml` & human review pending push authorization. |

## Tasks

| Task | Status | Short comment |
| --- | --- | --- |
| `G1-T1` Scaffold `goldbach-small-summand-palomar` & freeze `Challenge.lean` | Completed | Built cleanly (`2,708` jobs, `Mathlib`-only imports, `0` definition holes, 3 Release-1 roots). |
| `G1-T2` Formalize `G(N; h)`, primorial approximant `F_W(n)` & singular series `𝔖(n)` | Completed | `Goldbach/SingularSeries.lean`: `twinPrimeConst > 0`, `goldbachConst > 0`, `singularSeries n ≥ 2 * twinPrimeConst > 0`, CRT factorization of `primorialApprox`. |
| `G1-T3` Prove singular-series block convergence `‖F_W - 𝔖‖_I → 0` & `‖F_W‖_I² → C_W` | Completed | `Goldbach/SingularSeries.lean`: exact period mean-square `goldbachPartial w`, `tendsto_blockL2Sq_primorialApprox`, and `4^{ω(d)}` Euler-product tail `blockL2Sq_primorialApprox_sub_singularSeries_small`. |
| `G1-T4` Port two-residue shifted prime-pair sieve & prove Appendix B `‖A * f‖_I` bound | Completed | `Goldbach/Sieve/*` + `Goldbach/AppendixBSieve.lean`: `blockL2Sq_logGoldbach_sub_roughModel_small` (`0` errors, `0` warnings). |
| `G1-T5` Assemble Theorem 1 (`E = o(Y)`, `M → C`) & representation asymptotic (`Root 1`) | Completed | `Goldbach/Theorem1Assembly.lean`: `goldbachSmallSummand_asymptotic_of_windowAndU2` proved with `{propext, Classical.choice, Quot.sound}` only. |
| `G1-T6` Prove unit-interval discretization & prime-power removal from Prachar (`Root 2`) | Completed | `Goldbach/PracharReduction.lean`: `goldbachSmallSummand_of_pracharMeanSquare` proved with `{propext, Classical.choice, Quot.sound}` only. |
| `G1-T7` Prove closed-rectangle `ℚ` corner/concavity soundness for `(A.1)–(A.3)` | Completed | `Goldbach/RectangleSoundness.lean`: unreduced `QFrac` corner soundness & high-strip checker (`0` errors, `0` warnings). |
| `G1-T8` Kernel-verify rational rectangles at `η = 3701/10000` (`Root 3`) | Completed | `Goldbach/Certificate03701.lean`: `1,652` bisection leaves + `23` high-strip pieces proved by pure kernel `decide`; `SubmissionAudit` confirms `{propext, Classical.choice, Quot.sound}` only. |
| `G1-T9` Run Mac build, `audit_palomar_snapshot.py`, Colima `comparator --paranoid`, GitHub CI | Completed (Mac + Colima) | `bb084bb` passed Mac build, `audit_palomar_snapshot.py` (`0` errors), and Colima `aarch64` 6-kernel `lake comparator --paranoid` (`"Your solution is okay!"`). Hosted GitHub CI pending push approval. |
| `G1-T10` Metadata (`formalization.yaml`), provenance, fidelity audit & `HANDOFF-ONLY` packet | Completed (private push + guard green) | Pushed `2a2054c` to private `shaikidris/goldbach-small-summand-palomar`; GitHub `renderer-guard.yml` Run #1 (`46740389014`) passed (`15s`). `full-rehearsal.yml` Run #1 (`46740667370`) passed `manifest_guard`/`request_identity`/`profile`, then stopped at upstream anonymous HTTPS fetch of private repo (`exit 128`); full hosted `bwrap` + Verso render awaits repo visibility decision. |
