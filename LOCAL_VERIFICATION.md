# Local Verification Record (Goldbach Small-Summand Unconditional v1)

- **Date:** 2026-12-14 (macOS `arm64-apple-darwin24.6.0`, `24 GiB` RAM, Lean `v4.35.0` commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).
- **Build:** `lake build Challenge Goldbach.V1BundleGRH Solution SubmissionAudit` (`11,424` jobs, `EXIT=0`, `0` `sorry` in `Solution` and proof modules).
- **Axioms (`SubmissionAudit.lean`):** All four selected theorems depend strictly on `[propext, Classical.choice, Quot.sound]`; `0` `Lean.ofReduceBool`; `0` `native_decide`.
- **Palomar source check (`PalomarSubmission@e54accd4` `source_requirements`):** `1,505` local `.lean` files + `794` GRH `.lean` files, `0` issues.
- **Note on local offline pin & cache reuse:** Local verification ran against the identical `grh-compact-module` tree at `64fc79cabad35b89e913a49e1a8de11bb5ed5766` via a local path entry (and reused compatible prebuilt `.olean` caches under the shared local build workspace) before finalizing the `GoldbachSmallSummand` package name and pinning `lakefile.toml` and `lake-manifest.json` to `https://github.com/shaikidris/grh-compact-module.git@64fc79cabad35b89e913a49e1a8de11bb5ed5766`. Hosted Linux `palomar-standard-v1` rehearsal will re-verify cleanly from scratch over the pinned Git remote.

| Stage | Exit | Export Size | Export SHA-256 | Wall Time | Peak RSS |
| --- | --- | --- | --- | --- | --- |
| `leanexport Challenge` (4 theorems) | `0` | `68.367 MiB` | `a7a719145b4298fc220fd7af11509dd9d913321f01f06388a7c7670c76c0ff1f` | `65.8s` | `3.31 GiB` |
| `leanexport Solution` (v1 + GRH) | `0` | `5,054.994 MiB` | `f2c315dc519495f2d028cd716967ee1738dd72e9580c68c5c9c9f0cbfe9142a4` | `5,366.8s` | `7.29 GiB` |
| `lake comparator` (Lean default) | `0` | — | — | `1,740.6s` | `6.61 GiB` |
| `con-ron --verified --jobs=1` | `0` | `212,769` decls | — | `327.5s` | `5.70 GiB` |
| `leanchecker-paranoid --from-export` | `0` | — | — | `1,902.9s` | `7.32 GiB` |
| `nanoda_bin` (advisory) | `0` | — | — | `588.7s` | `7.16 GiB` |
