# Goldbach Representations with a Small Prime Summand — v1 Formalization (Lean 4)

This repository formalizes four hypothesis-free v1 declarations for Idris Ali
Shaik’s strengthened 12 December 2026 manuscript, *Goldbach representations with
a summand at most $X^{0.37+\varepsilon}$ for almost all even integers in
$(X, X + X^{3/4}]$*. In `Solution.lean`, analytic prime-distribution inputs for
Theorems 1 and 2, Proposition C.1, and the represented half of Proposition 3
Clause 2 are discharged via `LFunction_eq_zero_re` and `riemannHypothesis` in
the `Main` module of the pinned GRH port (standard axioms only); Theorem 2’s
spectral $(7\theta - 2)/16$ upgrade ($13/64$ at $\theta = 3/4$, $5/16$ at
$\theta = 1$) is excluded from this v1 release. Earlier deposited editions record
Theorem 1 at $\theta = 3/4, \eta > 0.37$, Theorem 2’s elementary $3/16$ bound,
and Proposition 3 prior to the 12 December extensions.
[Earlier manuscript, Zenodo v1.1](https://doi.org/10.5281/zenodo.24746794) ·
[Zenodo v1.0](https://doi.org/10.5281/zenodo.24682554) ·
[Source provenance](SOURCE_PROVENANCE.md)

Write $I = (X, X + Y]$, $I_e = \text{evenBlock } X\, Y$,
$P_h = \text{oddPrimesUpTo } h$ with cardinality $K_h = |P_h|$, $G(N; h)$ for
`smallGoldbachCount h N`, $E(X, Y; h)$ for `exceptionalEvenCount X Y h`,
$M(X, Y; h)$ for `goldbachPairMoment X Y h`, $C$ for `goldbachConst`, and
$\mathfrak{S}(n)$ for the even-integer formula `singularSeries n`.

## Selected declarations (`comparator.json`)

The four declarations below are selected by [`comparator.json`](comparator.json)
(`"definition_names": []`). Their statements live in [`Challenge.lean`](Challenge.lean)
and their proofs are exported by [`Solution.lean`](Solution.lean). Eight legacy
auxiliary definitions in `Challenge.lean` are retained verbatim from
`Goldbach/Definitions.lean` for exact shared-definition alignment and are not
referenced by any of the four selected theorems.

### Theorem 1 — Power-cutoff asymptotics

`Goldbach.theorem_1_power_cutoff_asymptotic`:
- For all block exponents $2/3 < \theta < 1$ and open summand exponents
  $1/3 < \eta < \min(\theta, 3/4)$ on $I = (X, X + X^\theta]$ with
  $h = \lfloor X^\eta \rfloor$ as $X \to \infty$:
  1. $M(X, X^\theta; h) \to C$,
  2. $E(X, X^\theta; h) / X^\theta \to 0$, and
  3. the block mean-square norm `blockL2Sq X (X^θ)` of the normalized
     discrepancy $(\log X / K_h) G(n; h) - \mathfrak{S}(n)$ tends to $0$.
- For every $2/3 < \theta < 1$, there exists a function
  $\varepsilon : \mathbb{R} \to \mathbb{R}$ (depending on $\theta$) with
  $\varepsilon(X) > 0$ for all $X$ and $\varepsilon(X) \to 0$ as $X \to \infty$
  such that all three limits hold at $h(X) = \lfloor X^{1/3 + \varepsilon(X)} \rfloor$.

### Algebraic open-range zero-density exponent margin (`d = 1/4`)

`Goldbach.theorem_1_zero_density_open_range_margin` certifies **only the purely
real-algebraic exponent inequality `(A.4)`** of Appendices A and D at fixed
$d = 1/4$ ($\theta = 3/4$); it does not formalize analytic zero-density bounds
for Dirichlet $L$-functions or a non-GRH proof of Theorem 1. For every
$\eta > 37/100$ and $z > 0$, there exists $u \in (1 - \eta, 63/100)$ with
$u + u/2 < 1$ and $u + 1/4 + 1/25 < 1$ such that for all $s \in [1/2, 1)$,
$\nu \in [z, 63/200]$, and $n, m \in \mathbb{R}$ satisfying the four piecewise
upper bounds (the `zeroDensityCount` / `zeroDensityGlobal` envelopes for
$\nu \ge 1/50$, and the finite-power envelopes over $1 \le k \le \lceil \tau/z \rceil$,
$\tau \le k\nu$ for $\tau \in \{u, 1/4\}$ when $z \le \nu < 1/50$), one has
$n + m < 2(1 - s)$. Its proof lifts a finite rational certificate verified by
kernel `decide` (zero `native_decide`, zero `Lean.ofReduceBool`) and is
completely independent of GRH/RH.

### Theorem 2 (elementary `θ/4` branch) and Proposition C.1

`Goldbach.theorem_2_logarithmic_cutoff_and_density_one_criterion` fixes
$1/2 < \theta \le 1$, a cutoff $h : \mathbb{R} \to \mathbb{N}$ with
$h(X) / (\log X \cdot \log\log X) \to \infty$ and eventually
$h(X) \le (\log X)^2$, and a threshold $t : \mathbb{R} \to \mathbb{R}$ with
eventually $0 \le t(X)$ and $t(X) / (K_{h(X)} / \log X) \to 0$:
- **Theorem 2 (elementary $\theta/4$ branch):** on $E = \text{evenBlock } X\, (X^\theta)$,
  $$\liminf_{X \to \infty} \frac{|\{N \in E : G(N; h(X)) > t(X)\}|}{|E|} \ge \frac{\theta}{4}$$
  (giving $3/16 = 18.75\%$ at $\theta = 3/4$ and $1/4 = 25\%$ at $\theta = 1$),
  and $\limsup_{X \to \infty} M(X, X^\theta; h(X)) \le 4 C / \theta$.
  (In Mathlib on $\mathbb{R}$, `limsup M ≤ 4 C / θ` does not syntactically
  carry `IsBoundedUnder (· ≤ ·) atTop`; however, `goldbachPairMoment ≥ 0` for
  $X > 0$ secures coboundedness, boundedness above of $M$ is explicitly proved
  at `Goldbach/TheoremTwoElementaryGRH.lean:771–780` (`hM_bdd`), and
  Proposition C.1 below independently excludes the unbounded case within the
  bundled theorem.)
- **Proposition C.1 (density-one criterion):** under the same hypotheses, the
  criterion $\limsup_{X \to \infty} M(X, X^\theta; h(X)) \le C$ implies
  $M(X, X^\theta; h(X)) \to C$,
  $|\{N \in E : G(N; h(X)) \le t(X)\}| / |E| \to 0$, and
  $E(X, X^\theta; h(X)) / |E| \to 0$.

### Proposition 3 — Critical cutoff and per-block obstruction

`Goldbach.proposition_3_critical_cutoff_and_obstruction` bundles five clauses:
1. **Subcritical vanishing on $Y = X^{3/4}$:** if
   $h(X) / (\log X \cdot \log\log X) \to 0$, the represented even fraction on
   $(X, X + X^{3/4}]$ tends to $0$.
2. **Two-sided critical positive fractions on $Y = X^{3/4}$:** for every
   $c > 0$, there exist $\delta, \varepsilon > 0$ such that for all sufficiently
   large $X$, at $k = \lfloor c \log X \cdot \log\log X \rfloor$, both the
   represented and unrepresented even fractions on $(X, X + X^{3/4}]$ are at
   least $\delta$ and $\varepsilon$ respectively.
3. **Universal critical-cutoff miss ($0 < \theta \le 1$):** for every
   $0 < \theta \le 1$ and $A > 0$, there exists $\varepsilon > 0$ such that for
   all sufficiently large $x$, uniformly over $x^\theta \le y \le x$ and
   $h \le A \log x \cdot \log\log x$, at least an $\varepsilon$-fraction of even
   integers in $(x, x + y]$ are unrepresented.
4. **Density-one necessity ($0 < \theta \le 1$):** for any $0 < \theta \le 1$
   and families with eventually $x^\theta \le Y(x) \le x$, vanishing exceptional
   even fraction forces $H(x) / (\log x \cdot \log\log x) \to \infty$.
5. **Per-block composite-complement obstruction ($0 < \theta \le 1$, Proposition C.4):**
   for every $0 < \theta \le 1$ and $C \ge 0$, there exists $\varepsilon > 0$
   such that for all sufficiently large $x$, uniformly over $x^\theta \le y \le x$
   and every finite set $P \subset \mathbb{N}$ chosen once for the block
   $(x, x + y]$ with $|P| \le C \log x$ and every $p \in P$ a positive odd
   integer satisfying $p \le \lfloor (\log x)^2 \rfloor$, at least an
   $\varepsilon$-fraction of even integers $n \in (x, x + y]$ have every
   $n - p$ ($p \in P$) composite with a proper divisor $2 \le d < n - p$.

## Proof inputs, scope limits, and verification

In `Solution.lean`, `LFunction_eq_zero_re` (Dirichlet GRH) in the `Main` module
of the pinned Lean `v4.35.0` module-system port `shaikidris/grh-compact-module`
(port of `lsernau/grh-lean`, Apache-2.0, originally authored by Levent Alpöge
with Claude) discharges both backward-window mean-square prime counting and
short von Mangoldt $U^2$ uniformity (`mangoldtModelU2Uniformity_grh`) in
Theorem 1, as well as short-interval progression counts in Theorem 2 and
Proposition C.1. `riemannHypothesis` in module `Main` discharges the
represented half of Proposition 3 Clause 2 (bundling Proposition 3 makes the
entire Lean constant `proposition_3_critical_cutoff_and_obstruction` depend on
`riemannHypothesis`, while Clauses 1, 3, 4, and 5 have non-RH/GRH subproofs).
`theorem_1_zero_density_open_range_margin` does not invoke GRH or RH.

**Excluded from this v1 release:** Theorem 2’s spectral Kuznetsov /
Deshouillers–Iwaniec upgrade to $(7\theta - 2)/16$ ($13/64$ at $\theta = 3/4$,
$5/16$ at $\theta = 1$, deferred to a future v2 release), Corollary 2.1, the
$2/15 < \eta < 1$ almost-every-block-start corollary, Table 1 cases
$\theta = 5/8, 2/3$ (and the $3/4 \le \eta < 4/5$ upper slice at $\theta = 4/5$),
Table 2 longer-block non-GRH certificates, Appendix B $\eta \ge 3/4$, the
$N, N + 2$ prescribed-displacements corollary, the unrestricted mod-6 comparison,
and the $5/8$ composite-complement large-prime-factor proposition.

The project uses Lean `v4.35.0` (`1,505` local `.lean` files plus `794` modules
from `grh-compact-module`). `Challenge.lean` imports `Mathlib` only and
contains four deliberate theorem holes; `Solution.lean` imports
`PrimeNumberTheoremAnd` and `grh-compact-module` (the manifest also pins the
non-inherited supporting packages `PrimeCert`, `leancert`, `checkdecls`, and
`LeanArchitect`) and depends strictly on Lean’s three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Dependency pins and local
verification logs are maintained separately.
[Source provenance](SOURCE_PROVENANCE.md) · [Local verification](LOCAL_VERIFICATION.md)
