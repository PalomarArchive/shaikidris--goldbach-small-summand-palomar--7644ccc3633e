module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factors
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Order.LiminfLimsup
@[expose] public section

/-!
# Palomar Challenge Surface: Goldbach Small-Summand Representations (v1)

Challenge surface for the four selected v1 declarations of Idris Ali Shaik,
*Goldbach representations with a summand at most $X^{0.37+\varepsilon}$ for
almost all even integers in $(X, X + X^{3/4}]$* (earlier deposited editions at
Zenodo `https://doi.org/10.5281/zenodo.24682554` and
`https://doi.org/10.5281/zenodo.24746794`; strengthened 12 December 2026
manuscript):

1. `Goldbach.theorem_1_power_cutoff_asymptotic`: power-cutoff asymptotics on
   all block exponents `2/3 < θ < 1` and open summand range
   `1/3 < η < min(θ, 3/4)`, plus the existential approaching-limit
   `1/3 + ε(X)` corollary.
2. `Goldbach.theorem_1_zero_density_open_range_margin`: purely real-algebraic
   exponent inequality `(A.4)` at `d = 1/4` (`θ = 3/4`) for all `η > 37/100`
   and `z > 0`.
3. `Goldbach.theorem_2_logarithmic_cutoff_and_density_one_criterion`: the
   elementary `θ/4` branch of Theorem 2 (`liminf ≥ θ/4` and
   `limsup M ≤ 4 C / θ`) and Proposition C.1 across `1/2 < θ ≤ 1`.
4. `Goldbach.proposition_3_critical_cutoff_and_obstruction`: subcritical
   vanishing and two-sided critical fractions on `(X, X + X^(3/4)]`, universal
   critical-cutoff miss and density-one necessity across `0 < θ ≤ 1`, and the
   per-block small-summand composite-complement obstruction.

This module imports `Mathlib` only and contains four deliberate theorem
`sorry`s (`"definition_names": []` in `comparator.json`). All definitions match
`Goldbach/Definitions.lean` verbatim in order and body; eight legacy auxiliary
definitions (`primorial`, `smallSummandError`, `autocorr`, `psiProg`,
`BackwardWindowMeanSquare`, `ShortGowersU2Uniformity`, `PracharMeanSquare`,
`zeroDensityMargin`) are retained for exact shared-definition alignment and are
not referenced by any of the four selected theorems.
-/

namespace Goldbach

/-- Integer block `I = (⌊X⌋₊, ⌊X + Y⌋₊]`. -/
noncomputable def intBlock (X Y : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊

/-- Even integers `I_e` lying in `intBlock X Y`. -/
noncomputable def evenBlock (X Y : ℝ) : Finset ℕ :=
  (intBlock X Y).filter fun n => Even n

/-- Finite set `P_h` of odd primes `3 ≤ p ≤ h`. -/
def oddPrimesUpTo (h : ℕ) : Finset ℕ :=
  (Finset.Icc 3 h).filter Nat.Prime

/-- Small-summand Goldbach count `G(N; h)`: number of odd primes `p ≤ h` with `p ≤ N` and `N - p` prime. -/
def smallGoldbachCount (h N : ℕ) : ℕ :=
  ((oddPrimesUpTo h).filter fun p => p ≤ N ∧ Nat.Prime (N - p)).card

/-- Number `E(X, Y; h)` of exceptional even integers `N ∈ evenBlock X Y` with `G(N; h) = 0`. -/
noncomputable def exceptionalEvenCount (X Y : ℝ) (h : ℕ) : ℕ :=
  ((evenBlock X Y).filter fun N => smallGoldbachCount h N = 0).card

/-- Number `r_h(d)` of odd prime pairs `p, p + d ∈ oddPrimesUpTo h` at difference `d`. -/
def smallPrimePairCount (h d : ℕ) : ℕ :=
  ((oddPrimesUpTo h).filter fun p => p + d ∈ oddPrimesUpTo h).card

/-- Number `T_{X,Y}(d)` of primes `q ∈ intBlock X Y` such that `q + d` is also prime. -/
noncomputable def blockPrimePairCount (X Y : ℝ) (d : ℕ) : ℕ :=
  ((intBlock X Y).filter fun q => Nat.Prime q ∧ Nat.Prime (q + d)).card

/-- Weighted prime-pair moment `M(X, Y; h) = (2 (log X)² / (Y K_h²)) ∑_{1 ≤ d ≤ h} r_h(d) T_{X,Y}(d)`, where `K_h = |oddPrimesUpTo h|`. -/
noncomputable def goldbachPairMoment (X Y : ℝ) (h : ℕ) : ℝ :=
  (2 * (Real.log X) ^ 2 / (Y * ((oddPrimesUpTo h).card : ℝ) ^ 2)) *
    ∑ d ∈ Finset.Icc 1 h, (smallPrimePairCount h d : ℝ) * (blockPrimePairCount X Y d : ℝ)

/-- Block mean-square norm `‖v‖_I² = (1 / Y) ∑_{N ∈ evenBlock X Y} v(N)²`. -/
noncomputable def blockL2Sq (X Y : ℝ) (v : ℕ → ℝ) : ℝ :=
  (1 / Y) * ∑ N ∈ evenBlock X Y, (v N) ^ 2

/-- Legacy auxiliary definition retained verbatim from `Goldbach/Definitions.lean` (not referenced by the four selected v1 theorems): product of primes strictly below `w`. -/
def primorial (w : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range w).filter Nat.Prime, p

/-- Twin-prime constant `C_2 = ∏_{p > 2} (1 - 1 / (p - 1)²)`. -/
noncomputable def twinPrimeConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)

/-- Goldbach pair-moment constant `C = ∏_p (1 + 1 / (p - 1)³)` (note `p = 2` contributes factor `2`, matching `2 ∏_{p > 2} (1 + 1 / (p - 1)³)`). -/
noncomputable def goldbachConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime}, (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3)

/-- Even-integer Goldbach singular series formula `𝔖(n) = 2 C_2 ∏_{p ∣ n, p > 2} (p - 1)/(p - 2)` (evaluated only on `evenBlock X Y`; does not encode vanishing on odd `n`). -/
noncomputable def singularSeries (n : ℕ) : ℝ :=
  2 * twinPrimeConst *
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- Legacy auxiliary definition retained verbatim from `Goldbach/Definitions.lean` (not referenced by the four selected v1 theorems): W-tricked small-summand prime discrepancy. -/
noncomputable def smallSummandError (h w : ℕ) (j : ℤ) : ℝ :=
  if 1 ≤ j ∧ j ≤ (h : ℤ) then
    let n : ℕ := j.toNat
    (if n ∈ oddPrimesUpTo h then Real.log (h : ℝ) else 0) -
    (if Nat.Coprime n (primorial w) then
      (primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)
     else 0)
  else 0

/-- Legacy auxiliary definition retained verbatim from `Goldbach/Definitions.lean` (not referenced by the four selected v1 theorems): finite autocorrelation on `[1, h]`. -/
def autocorr (v : ℤ → ℝ) (h : ℕ) (d : ℤ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), v j * v (j + d)

/-- Legacy auxiliary definition retained verbatim from `Goldbach/Definitions.lean` (not referenced by the four selected v1 theorems): Chebyshev `ψ(y; W, a)` in a residue class. -/
noncomputable def psiProg (y : ℝ) (W a : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun j => j % W = a % W),
    ArithmeticFunction.vonMangoldt j

/-- Legacy auxiliary predicate retained verbatim from `Goldbach/Definitions.lean` (not assumed or referenced by the four selected v1 theorems): backward-window mean-square prime counting in progressions. -/
def BackwardWindowMeanSquare (θ η : ℝ) : Prop :=
  ∀ W a : ℕ, 1 ≤ W → Nat.Coprime a W →
    Filter.Tendsto
      (fun X : ℝ =>
        let Y : ℝ := X ^ θ
        let h : ℕ := ⌊X ^ η⌋₊
        (1 / Y) * ∑ n ∈ intBlock X Y,
          ((Real.log X / (h : ℝ)) *
            (((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
           1 / (Nat.totient W : ℝ)) ^ 2)
      Filter.atTop (nhds 0)

/-- Legacy auxiliary predicate retained verbatim from `Goldbach/Definitions.lean` (not assumed or referenced by the four selected v1 theorems): short Gowers `U²` uniformity of `smallSummandError`. -/
def ShortGowersU2Uniformity : Prop :=
  ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ w : ℕ, 4 ≤ w → ∀ᶠ h : ℕ in Filter.atTop,
    ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      (autocorr (smallSummandError h w) h d) ^ 2 ≤
    C₀ * (h : ℝ) ^ 3 * ((Real.log (h : ℝ)) ^ (-c) + (w : ℝ) ^ (-c)) ^ 4

/-- Legacy auxiliary predicate retained verbatim from `Goldbach/Definitions.lean` (not assumed or referenced by the four selected v1 theorems): Prachar-style progression mean-square bound. -/
def PracharMeanSquare : Prop :=
  ∀ W : ℕ, 1 ≤ W → ∃ C_W : ℝ, 0 < C_W ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x →
      ∑ a ∈ (Finset.range W).filter (fun a => Nat.Coprime a W),
        ∫ y in x..(2 * x),
          (psiProg (y + (h : ℝ)) W a - psiProg y W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 ≤
      C_W * x * (h : ℝ) * (Real.log ((W : ℝ) * x)) ^ 2

/-- Algebraic large-length (`ν ≥ 1/50`) zero-density exponent envelope `P_τ(s, ν)` from Appendix A (equation `(A.3)`), initialized at the trivial bound `τ` and folding `min` over powers `k ∈ {1, …, 36}` of the discrete mean-value (`τ + k(1 - 2s)ν`), Montgomery–Halász–Huxley (`τ + k(4 - 6s)ν`), and Guth–Maynard (`max(k(18/5 - 4s)ν, τ + k(12/5 - 4s)ν)`) large-value exponent bounds paired with `2k(1 - s)ν`. -/
noncomputable def zeroDensityCount (τ s ν : ℝ) : ℝ :=
  (List.range' 1 36).foldl (fun acc k =>
    let kr : ℝ := (k : ℝ)
    let off := min (τ + kr * (1 - 2 * s) * ν)
      (min (τ + kr * (4 - 6 * s) * ν)
        (max (kr * ((18 : ℝ) / 5 - 4 * s) * ν) (τ + kr * ((12 : ℝ) / 5 - 4 * s) * ν)))
    min acc (max (kr * (2 * (1 - s) * ν)) off)) τ

/-- Global zero-density exponent envelope `min(12/5, 3/(2 - s)) · u · (1 - s)` from Appendix A (combining the Huxley `12/5` and Ingham / Chen–Gupta–Li `3/(2 - s)` fixed-conductor density exponents). -/
noncomputable def zeroDensityGlobal (u s : ℝ) : ℝ :=
  min ((12 : ℝ) / 5) (3 / (2 - s)) * u * (1 - s)

/-- Legacy auxiliary definition retained verbatim from `Goldbach/Definitions.lean` (not referenced by the four selected v1 theorems): pointwise margin `2(1 - s) - n - m` of `(A.4)` for general `θ`. -/
noncomputable def zeroDensityMargin (θ u s ν : ℝ) : ℝ :=
  let d : ℝ := 1 - θ
  let n : ℝ := min (zeroDensityCount u s ν) (zeroDensityGlobal u s)
  let m : ℝ := min n (zeroDensityCount d s ν)
  2 * (1 - s) - n - m

open Filter Finset
open scoped Topology Classical

/-- **Theorem 1 (Power-Cutoff Goldbach Asymptotics on `2/3 < θ < 1`, `1/3 < η < min(θ, 3/4)`
and Existential Approaching-Limit `1/3 + ε(X)` Corollary).**
1. For all block exponents `2/3 < θ < 1` and all open-range summand exponents
   `1/3 < η < min(θ, 3/4)`, on `I = (X, X + X^θ]` with `h = ⌊X^η⌋₊` as `X → ∞`:
   the weighted pair moment `goldbachPairMoment X (X^θ) h` tends to `goldbachConst`,
   the exceptional even ratio `exceptionalEvenCount X (X^θ) h / X^θ` tends to `0`, and
   the block mean-square norm `blockL2Sq X (X^θ)` of the normalized discrepancy
   `(log X / K_h) G(n; h) - singularSeries n` (where `K_h = |oddPrimesUpTo h|`) tends to `0`.
2. For every `2/3 < θ < 1`, there exists `ε : ℝ → ℝ` (depending on `θ`) with `ε(X) > 0`
   for all `X` and `ε(X) → 0` as `X → ∞` such that all three limits hold with
   `h(X) = ⌊X^(1/3 + ε(X))⌋₊`. -/
theorem theorem_1_power_cutoff_asymptotic :
    (∀ θ η : ℝ, 2 / 3 < θ → θ < 1 → 1 / 3 < η → η < θ → η < 3 / 4 →
      Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) ⌊X ^ η⌋₊)
        atTop (𝓝 goldbachConst) ∧
      Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ θ) ⌊X ^ η⌋₊ : ℝ) / X ^ θ)
        atTop (𝓝 0) ∧
      Tendsto (fun X : ℝ =>
        blockL2Sq X (X ^ θ) fun n =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
            (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n)
        atTop (𝓝 0)) ∧
    (∀ θ : ℝ, 2 / 3 < θ → θ < 1 →
      ∃ ε : ℝ → ℝ, (∀ X : ℝ, 0 < ε X) ∧ Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) ⌊X ^ (1 / 3 + ε X)⌋₊)
          atTop (𝓝 goldbachConst) ∧
        Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ θ) ⌊X ^ (1 / 3 + ε X)⌋₊ : ℝ) / X ^ θ)
          atTop (𝓝 0) ∧
        Tendsto (fun X : ℝ =>
          blockL2Sq X (X ^ θ) fun n =>
            (Real.log X / ((oddPrimesUpTo ⌊X ^ (1 / 3 + ε X)⌋₊).card : ℝ)) *
              (smallGoldbachCount ⌊X ^ (1 / 3 + ε X)⌋₊ n : ℝ) - singularSeries n)
          atTop (𝓝 0)) := by
  sorry

/-- **Algebraic Open-Range `η > 37/100` Zero-Density Exponent Margin at `d = 1/4` (Appendices A and D).**
Purely real-algebraic exponent inequality `(A.4)` for fixed `d = 1/4` (`θ = 3/4`); this
declaration does not formalize analytic zero-density estimates for Dirichlet `L`-functions
or a non-GRH proof of Theorem 1. For every `η > 37/100` and every `z > 0`, there exists
`u ∈ (1 - η, 63/100)` satisfying `u + u/2 < 1` and `u + 1/4 + 1/25 < 1` such that for all
reals `s ∈ [1/2, 1)`, `ν ∈ [z, 63/200]`, and `n, m : ℝ` obeying the four piecewise upper bounds:
- when `ν ≥ 1/50`: `n ≤ min (zeroDensityCount u s ν) (zeroDensityGlobal u s)` and
  `m ≤ min (min (zeroDensityCount u s ν) (zeroDensityGlobal u s)) (zeroDensityCount (1/4) s ν)`;
- when `ν < 1/50`: `n ≤ max (2(1 - s) k ν) (u + (1 - 2s) k ν)` for every `k : ℕ` with
  `1 ≤ k ≤ ⌈u / z⌉₊` and `u ≤ k ν`, and `m ≤ max (2(1 - s) k ν) (1/4 + (1 - 2s) k ν)`
  for every `k : ℕ` with `1 ≤ k ≤ ⌈(1/4) / z⌉₊` and `1/4 ≤ k ν`,
we have `n + m < 2(1 - s)`. -/
theorem theorem_1_zero_density_open_range_margin :
    ∀ η z : ℝ, (37 : ℝ) / 100 < η → 0 < z →
      ∃ u : ℝ, 1 - η < u ∧ u < 63 / 100 ∧ u + u / 2 < 1 ∧ u + 1 / 4 + 1 / 25 < 1 ∧
        ∀ s ν n m : ℝ, (1 : ℝ) / 2 ≤ s → s < 1 → z ≤ ν → ν ≤ 63 / 200 →
        ((1 : ℝ) / 50 ≤ ν →
          n ≤ min (zeroDensityCount u s ν) (zeroDensityGlobal u s)) →
        ((1 : ℝ) / 50 ≤ ν →
          m ≤ min (min (zeroDensityCount u s ν) (zeroDensityGlobal u s))
            (zeroDensityCount (1 / 4) s ν)) →
        (ν < (1 : ℝ) / 50 → ∀ k : ℕ, 1 ≤ k → k ≤ ⌈u / z⌉₊ → u ≤ (k : ℝ) * ν →
          n ≤ max (2 * (1 - s) * (k : ℝ) * ν) (u + (1 - 2 * s) * (k : ℝ) * ν)) →
        (ν < (1 : ℝ) / 50 → ∀ k : ℕ, 1 ≤ k → k ≤ ⌈((1 : ℝ) / 4) / z⌉₊ →
          (1 : ℝ) / 4 ≤ (k : ℝ) * ν →
          m ≤ max (2 * (1 - s) * (k : ℝ) * ν) ((1 : ℝ) / 4 + (1 - 2 * s) * (k : ℝ) * ν)) →
        n + m < 2 * (1 - s) := by
  sorry

/-- **Theorem 2 (Elementary `θ/4` Branch on `1/2 < θ ≤ 1`) and Proposition C.1 (Density-One Criterion).**
Fix `1/2 < θ ≤ 1`, a cutoff `h : ℝ → ℕ` with `h(X) / (log X · log log X) → ∞` and eventually
`h(X) ≤ (log X)²`, and a threshold `t : ℝ → ℝ` with eventually `0 ≤ t(X)` and
`t(X) / (K_{h(X)} / log X) → 0` (where `K_h = |oddPrimesUpTo h|`).
1. On `E = evenBlock X (X^θ)`, `θ/4 ≤ liminf_{X → ∞} |{N ∈ E : t(X) < G(N; h(X))}| / |E|`
   (giving `3/16 = 18.75%` at `θ = 3/4` and `1/4 = 25%` at `θ = 1`), and
   `limsup_{X → ∞} goldbachPairMoment X (X^θ) (h X) ≤ 4 · goldbachConst / θ`.
   Note on Mathlib's `ℝ`-valued `Filter.limsup`: although Conjunct 1 does not syntactically
   conjoin `IsBoundedUnder (· ≤ ·) atTop`, `goldbachPairMoment X (X^θ) (h X)` is nonnegative
   for all `X > 0` (securing `IsCoboundedUnder (· ≤ ·) atTop`), and Conjunct 2 (Proposition C.1)
   independently excludes the unbounded-above case purely from this bundled statement
   (`¬ IsBoundedUnder (· ≤ ·) atTop` yields `limsup = Real.sInf ∅ = 0 ≤ goldbachConst`,
   which by Conjunct 2 forces `Tendsto ... (𝓝 goldbachConst)` and hence eventual boundedness above).
2. (Proposition C.1) Under the same hypotheses, the criterion
   `limsup_{X → ∞} goldbachPairMoment X (X^θ) (h X) ≤ goldbachConst` implies that
   `goldbachPairMoment X (X^θ) (h X) → goldbachConst`, the fraction of `N ∈ E` with
   `G(N; h(X)) ≤ t(X)` tends to `0`, and `exceptionalEvenCount X (X^θ) (h X) / |E| → 0`. -/
theorem theorem_2_logarithmic_cutoff_and_density_one_criterion :
    (∀ (θ : ℝ) (h : ℝ → ℕ) (t : ℝ → ℝ), 1 / 2 < θ → θ ≤ 1 →
      Tendsto (fun X : ℝ => (h X : ℝ) / (Real.log X * Real.log (Real.log X))) atTop atTop →
      (∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X) ^ 2) →
      (∀ᶠ X : ℝ in atTop, 0 ≤ t X) →
      Tendsto (fun X : ℝ => t X / (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0) →
      θ / 4 ≤ liminf (fun X : ℝ =>
        let E := evenBlock X (X ^ θ)
        ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ))
        atTop ∧
      limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop ≤
        4 * goldbachConst / θ) ∧
    (∀ (θ : ℝ) (h : ℝ → ℕ) (t : ℝ → ℝ), 1 / 2 < θ → θ ≤ 1 →
      Tendsto (fun X : ℝ => (h X : ℝ) / (Real.log X * Real.log (Real.log X))) atTop atTop →
      (∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X) ^ 2) →
      (∀ᶠ X : ℝ in atTop, 0 ≤ t X) →
      Tendsto (fun X : ℝ => t X / (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0) →
      limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop ≤ goldbachConst →
      Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop (𝓝 goldbachConst) ∧
      Tendsto (fun X : ℝ =>
        let E := evenBlock X (X ^ θ)
        ((E.filter (fun N => (smallGoldbachCount (h X) N : ℝ) ≤ t X)).card : ℝ) / (E.card : ℝ))
        atTop (𝓝 0) ∧
      Tendsto (fun X : ℝ =>
        (exceptionalEvenCount X (X ^ θ) (h X) : ℝ) / ((evenBlock X (X ^ θ)).card : ℝ))
        atTop (𝓝 0)) := by
  sorry

/-- **Proposition 3 (Critical-Cutoff Threshold `h ≍ log X · log log X` and Per-Block
Composite-Complement Obstruction).**
1. (Subcritical vanishing on `Y = X^(3/4)`) Whenever `h(X) / (log X · log log X) → 0`,
   the represented even fraction `|{N ∈ evenBlock X (X^(3/4)) : 0 < G(N; h(X))}| / |evenBlock|`
   tends to `0` as `X → ∞`.
2. (Two-sided critical positive fractions on `Y = X^(3/4)`) For every fixed `c > 0`, there
   exist `δ, ε > 0` such that for all sufficiently large `X`, at `k = ⌊c · log X · log log X⌋₊`,
   both the represented fraction and the unrepresented fraction `exceptionalEvenCount / |evenBlock|`
   on `(X, X + X^(3/4)]` are at least `δ` and `ε` respectively.
3. (Universal critical-cutoff miss across `0 < θ ≤ 1`) For every `0 < θ ≤ 1` and `A > 0`,
   there exists `ε > 0` such that for all sufficiently large `x`, uniformly over all
   `x^θ ≤ y ≤ x` and all `h : ℕ` with `h ≤ A · log x · log log x`, the unrepresented
   even fraction `exceptionalEvenCount x y h / |evenBlock x y|` in `(x, x + y]` is at least `ε`.
4. (Density-one necessity across `0 < θ ≤ 1`) For every `0 < θ ≤ 1` and families `Y : ℝ → ℝ`,
   `H : ℝ → ℕ` with eventually `x^θ ≤ Y(x) ≤ x`, if
   `exceptionalEvenCount x (Y x) (H x) / |evenBlock x (Y x)| → 0`, then
   `H(x) / (log x · log log x) → ∞`.
5. (Per-block composite-complement obstruction across `0 < θ ≤ 1`, Proposition C.4) For every
   `0 < θ ≤ 1` and `C ≥ 0`, there exists `ε > 0` (depending only on `θ, C`) such that for all
   sufficiently large `x`, uniformly over all `x^θ ≤ y ≤ x` and every finite set `P : Finset ℕ`
   chosen once for the block `(x, x + y]` consisting of at most `C · log x` positive odd integers
   `p ≤ ⌊(log x)²⌋₊` (`p % 2 = 1`), at least an `ε`-fraction of even integers `n ∈ (⌊x⌋₊, ⌊x + y⌋₊]`
   (equivalently `evenBlock x y`, since `n % 2 = 0 ↔ Even n`) have every `n - p` (`p ∈ P`)
   composite with a proper divisor `2 ≤ d < n - p`. -/
theorem proposition_3_critical_cutoff_and_obstruction :
    (∀ h : ℝ → ℕ,
      Tendsto (fun X : ℝ => (h X : ℝ) / (Real.log X * Real.log (Real.log X))) atTop (𝓝 0) →
      Tendsto (fun X : ℝ =>
        let Y := X ^ (3 / 4 : ℝ)
        (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount (h X) N)).card : ℝ) /
          ((evenBlock X Y).card : ℝ)) atTop (𝓝 0)) ∧
    (∀ c : ℝ, 0 < c →
      ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ᶠ X : ℝ in atTop,
        let Y := X ^ (3 / 4 : ℝ)
        let k := ⌊c * Real.log X * Real.log (Real.log X)⌋₊
        δ ≤ (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount k N)).card : ℝ) /
          ((evenBlock X Y).card : ℝ) ∧
        ε ≤ (exceptionalEvenCount X Y k : ℝ) / ((evenBlock X Y).card : ℝ)) ∧
    (∀ θ A : ℝ, 0 < θ → θ ≤ 1 → 0 < A →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
        x ^ θ ≤ y → y ≤ x → ∀ h : ℕ,
        (h : ℝ) ≤ A * Real.log x * Real.log (Real.log x) →
        ε ≤ (exceptionalEvenCount x y h : ℝ) / (evenBlock x y).card) ∧
    (∀ (θ : ℝ) (Y : ℝ → ℝ) (H : ℝ → ℕ), 0 < θ → θ ≤ 1 →
      (∀ᶠ x : ℝ in atTop, x ^ θ ≤ Y x ∧ Y x ≤ x) →
      Tendsto (fun x : ℝ =>
        (exceptionalEvenCount x (Y x) (H x) : ℝ) / (evenBlock x (Y x)).card) atTop (𝓝 0) →
      Tendsto (fun x : ℝ => (H x : ℝ) / (Real.log x * Real.log (Real.log x))) atTop atTop) ∧
    (∀ θ C : ℝ, 0 < θ → θ ≤ 1 → 0 ≤ C →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
        x ^ θ ≤ y → y ≤ x →
        ∀ P : Finset ℕ,
          (∀ p ∈ P, p ≤ ⌊(Real.log x) ^ 2⌋₊ ∧ p % 2 = 1) → (P.card : ℝ) ≤ C * Real.log x →
          let B := Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊
          let E := B.filter (fun n => n % 2 = 0)
          ε ≤ (((E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ,
            d ∣ n - p ∧ 2 ≤ d ∧ d < n - p)).card : ℝ) / (E.card : ℝ))) := by
  sorry

end Goldbach
