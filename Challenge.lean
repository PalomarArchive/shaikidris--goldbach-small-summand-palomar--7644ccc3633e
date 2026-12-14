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

This module defines the unconditional theorem contract for the main theorems of:

> Idris Ali Shaik, *Goldbach representations with a summand at most
> $X^{0.37+\varepsilon}$ for almost all even integers in $(X, X + X^{3/4}]$*
> (Zenodo DOI `https://doi.org/10.5281/zenodo.24682554`).

It imports `Mathlib` only and contains four deliberate theorem `sorry`s with
zero definition holes (`"definition_names": []` in `comparator.json`).
All definitions match `Goldbach/Definitions.lean` verbatim in order and body.
-/

namespace Goldbach

noncomputable def intBlock (X Y : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊

noncomputable def evenBlock (X Y : ℝ) : Finset ℕ :=
  (intBlock X Y).filter fun n => Even n

def oddPrimesUpTo (h : ℕ) : Finset ℕ :=
  (Finset.Icc 3 h).filter Nat.Prime

def smallGoldbachCount (h N : ℕ) : ℕ :=
  ((oddPrimesUpTo h).filter fun p => p ≤ N ∧ Nat.Prime (N - p)).card

noncomputable def exceptionalEvenCount (X Y : ℝ) (h : ℕ) : ℕ :=
  ((evenBlock X Y).filter fun N => smallGoldbachCount h N = 0).card

def smallPrimePairCount (h d : ℕ) : ℕ :=
  ((oddPrimesUpTo h).filter fun p => p + d ∈ oddPrimesUpTo h).card

noncomputable def blockPrimePairCount (X Y : ℝ) (d : ℕ) : ℕ :=
  ((intBlock X Y).filter fun q => Nat.Prime q ∧ Nat.Prime (q + d)).card

noncomputable def goldbachPairMoment (X Y : ℝ) (h : ℕ) : ℝ :=
  (2 * (Real.log X) ^ 2 / (Y * ((oddPrimesUpTo h).card : ℝ) ^ 2)) *
    ∑ d ∈ Finset.Icc 1 h, (smallPrimePairCount h d : ℝ) * (blockPrimePairCount X Y d : ℝ)

noncomputable def blockL2Sq (X Y : ℝ) (v : ℕ → ℝ) : ℝ :=
  (1 / Y) * ∑ N ∈ evenBlock X Y, (v N) ^ 2

def primorial (w : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range w).filter Nat.Prime, p

noncomputable def twinPrimeConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)

noncomputable def goldbachConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime}, (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3)

noncomputable def singularSeries (n : ℕ) : ℝ :=
  2 * twinPrimeConst *
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

noncomputable def smallSummandError (h w : ℕ) (j : ℤ) : ℝ :=
  if 1 ≤ j ∧ j ≤ (h : ℤ) then
    let n : ℕ := j.toNat
    (if n ∈ oddPrimesUpTo h then Real.log (h : ℝ) else 0) -
    (if Nat.Coprime n (primorial w) then
      (primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)
     else 0)
  else 0

def autocorr (v : ℤ → ℝ) (h : ℕ) (d : ℤ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), v j * v (j + d)

noncomputable def psiProg (y : ℝ) (W a : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun j => j % W = a % W),
    ArithmeticFunction.vonMangoldt j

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

def ShortGowersU2Uniformity : Prop :=
  ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ w : ℕ, 4 ≤ w → ∀ᶠ h : ℕ in Filter.atTop,
    ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      (autocorr (smallSummandError h w) h d) ^ 2 ≤
    C₀ * (h : ℝ) ^ 3 * ((Real.log (h : ℝ)) ^ (-c) + (w : ℝ) ^ (-c)) ^ 4

def PracharMeanSquare : Prop :=
  ∀ W : ℕ, 1 ≤ W → ∃ C_W : ℝ, 0 < C_W ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x →
      ∑ a ∈ (Finset.range W).filter (fun a => Nat.Coprime a W),
        ∫ y in x..(2 * x),
          (psiProg (y + (h : ℝ)) W a - psiProg y W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 ≤
      C_W * x * (h : ℝ) * (Real.log ((W : ℝ) * x)) ^ 2

noncomputable def zeroDensityCount (τ s ν : ℝ) : ℝ :=
  (List.range' 1 36).foldl (fun acc k =>
    let kr : ℝ := (k : ℝ)
    let off := min (τ + kr * (1 - 2 * s) * ν)
      (min (τ + kr * (4 - 6 * s) * ν)
        (max (kr * ((18 : ℝ) / 5 - 4 * s) * ν) (τ + kr * ((12 : ℝ) / 5 - 4 * s) * ν)))
    min acc (max (kr * (2 * (1 - s) * ν)) off)) τ

noncomputable def zeroDensityGlobal (u s : ℝ) : ℝ :=
  min ((12 : ℝ) / 5) (3 / (2 - s)) * u * (1 - s)

noncomputable def zeroDensityMargin (θ u s ν : ℝ) : ℝ :=
  let d : ℝ := 1 - θ
  let n : ℝ := min (zeroDensityCount u s ν) (zeroDensityGlobal u s)
  let m : ℝ := min n (zeroDensityCount d s ν)
  2 * (1 - s) - n - m

open Filter Finset
open scoped Topology Classical

/-- **Theorem 1 (Power-Cutoff Goldbach Asymptotics on `2/3 < θ < 1`, `1/3 < η < min(θ, 3/4)`
and Approaching-Limit `1/3 + ε(X)` Corollary).**
Unconditionally (discharging both backward-window mean-square prime counting and short
von Mangoldt `U²` uniformity via the verified `GRH` dependency):
1. For every `2/3 < θ < 1` and every `1/3 < η < min(θ, 3/4)` (strictly improving the
   manuscript's `0.37 < η < 3/4` at `θ = 3/4` and covering all prescribed block lengths
   `2/3 < θ < 1`), on `I = (X, X + X^θ]` with `h = ⌊X^η⌋₊`, the pair moment converges to
   `goldbachConst`, the exceptional even fraction `E(X; h) / X^θ` tends to `0`, and the
   normalized `L²` discrepancy `‖(log X / K_h) G(·; h) - 𝔖‖_I²` tends to `0`.
2. For every `2/3 < θ < 1`, there exists `ε : ℝ → ℝ` with `ε(X) > 0` and `ε(X) → 0`
   such that all three asymptotic limits hold at `h(X) = ⌊X^(1/3 + ε(X))⌋₊`. -/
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

/-- **Unconditional Open-Range `η > 37/100` Zero-Density Exponent Margin (Appendix A / D).**
Completely independently of GRH (verified by pure kernel `decide` over exact unreduced
integer fractions, zero `native_decide`): for every `η > 37/100` and every `z > 0`, there
exists a single truncation height `u ∈ (1 - η, 63/100)` with `u + u/2 < 1` and
`u + 1/4 + 1/25 < 1` such that `n + m < 2(1 - s)` throughout `s ∈ [1/2, 1)` and
`ν ∈ [z, 63/200]`, covering both the large-length (`ν ≥ 1/50`) envelope and the
small-length (`z ≤ ν < 1/50`) finite-power regime. -/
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

/-- **Theorem 2 (Logarithmic-Cutoff Positive Proportion & Pair-Moment Bound on `1/2 < θ ≤ 1`)
and Proposition C.1 (Density-One Criterion).**
1. For every `1/2 < θ ≤ 1`, every supercritical cutoff `h(X) / (log X · log log X) → ∞`
   with `h(X) ≤ (log X)²`, and every nonnegative threshold `t(X) = o(K_{h(X)} / log X)`,
   the lower density of even integers `N ∈ (X, X + X^θ]` with `G(N; h(X)) > t(X)` is at
   least `θ/4` (giving `3/16 = 18.75%` on three-quarter blocks `θ = 3/4` and `1/4 = 25%`
   on dyadic blocks `θ = 1`), and `limsup M(X, X^θ; h(X)) ≤ 4 C / θ`.
2. (Proposition C.1) Under the same hypotheses, if `limsup M(X, X^θ; h(X)) ≤ C`, then
   `M(X, X^θ; h(X)) → C`, the fraction of even integers with `G(N; h(X)) ≤ t(X)` tends
   to `0`, and `E(X, X^θ; h(X)) / |I_e| → 0`. -/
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

/-- **Proposition 3 (Critical-Cutoff Threshold `h ≍ log X · log log X` and Adaptive
Composite-Complement Obstruction).**
1. (Subcritical vanishing) Whenever `h(X) / (log X · log log X) → 0`, the represented
   even fraction on `(X, X + X^(3/4)]` tends to `0`.
2. (Two-sided critical positive fractions) For every fixed `c > 0`, at
   `h(X) = ⌊c · log X · log log X⌋₊` on `(X, X + X^(3/4)]`, both the represented and
   unrepresented even fractions remain bounded below by positive constants `δ, ε > 0`.
3. (Universal critical-cutoff miss & density-one necessity) For every `0 < θ ≤ 1` and
   `A > 0`, uniformly over all `X^θ ≤ y ≤ X` and `h ≤ A · log X · log log X`, a positive
   fraction `ε > 0` of even integers remain unrepresented; consequently, density one on
   any admissible family `X^θ ≤ Y(X) ≤ X` forces `H(X) / (log X · log log X) → ∞`.
4. (Adaptive composite-complement obstruction) For every `0 < θ ≤ 1` and `C ≥ 0`,
   uniformly over all `X^θ ≤ y ≤ X` and every finite set `P` of at most `C · log X` odd
   integers `≤ ⌊(log X)²⌋₊`, at least an `ε`-fraction of even integers `n ∈ (X, X + y]`
   have every `n - p` (`p ∈ P`) composite with an explicit proper divisor `2 ≤ d < n - p`. -/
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
