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
@[expose] public section

/-!
# Palomar Challenge Surface: Goldbach Small-Summand Representations (Release 1)

This module defines the Release-1 theorem contract for Theorem 1, the Prachar
mean-square corollary, and the unconditional `0.3701` zero-density exponent
certificate of:

> Idris Ali Shaik, *Goldbach representations with a summand at most
> $X^{0.37+\varepsilon}$ for almost all even integers in $(X, X + X^{3/4}]$*.

It imports `Mathlib` only and contains three deliberate theorem `sorry`s with
zero definition holes (`"definition_names": []` in `comparator.json`).
-/

namespace Goldbach

/-- Integer block `I = (X, X + Y] ∩ ℤ` represented as `Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊`. -/
noncomputable def intBlock (X Y : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊

/-- Even integer block `I_e = (X, X + Y] ∩ 2ℤ`. -/
noncomputable def evenBlock (X Y : ℝ) : Finset ℕ :=
  (intBlock X Y).filter fun n => Even n

/-- Set `P_h` of odd primes at most `h`. -/
def oddPrimesUpTo (h : ℕ) : Finset ℕ :=
  (Finset.Icc 3 h).filter Nat.Prime

/-- `G(N; h)`: number of odd primes `p ≤ h` such that `N - p` is prime. -/
def smallGoldbachCount (h N : ℕ) : ℕ :=
  ((oddPrimesUpTo h).filter fun p => p ≤ N ∧ Nat.Prime (N - p)).card

/-- `E(X; h)`: number of even integers `N ∈ I_e` with `G(N; h) = 0`. -/
noncomputable def exceptionalEvenCount (X Y : ℝ) (h : ℕ) : ℕ :=
  ((evenBlock X Y).filter fun N => smallGoldbachCount h N = 0).card

/-- `r_h(d)`: number of `p ∈ P_h` with `p + d ∈ P_h`. -/
def smallPrimePairCount (h d : ℕ) : ℕ :=
  ((oddPrimesUpTo h).filter fun p => p + d ∈ oddPrimesUpTo h).card

/-- `T_X(d)`: number of primes `q ∈ I` with `q + d` prime. -/
noncomputable def blockPrimePairCount (X Y : ℝ) (d : ℕ) : ℕ :=
  ((intBlock X Y).filter fun q => Nat.Prime q ∧ Nat.Prime (q + d)).card

/-- Normalized prime-pair moment `M(X; h)`. -/
noncomputable def goldbachPairMoment (X Y : ℝ) (h : ℕ) : ℝ :=
  (2 * (Real.log X) ^ 2 / (Y * ((oddPrimesUpTo h).card : ℝ) ^ 2)) *
    ∑ d ∈ Finset.Icc 1 h, (smallPrimePairCount h d : ℝ) * (blockPrimePairCount X Y d : ℝ)

/-- Squared block `L²` norm `‖v‖_I² = Y⁻¹ ∑_{N ∈ I_e} v(N)²`. -/
noncomputable def blockL2Sq (X Y : ℝ) (v : ℕ → ℝ) : ℝ :=
  (1 / Y) * ∑ N ∈ evenBlock X Y, (v N) ^ 2

/-- Primorial `W = ∏_{p < w, p prime} p`. -/
def primorial (w : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range w).filter Nat.Prime, p

/-- Twin-prime constant `C₂ = ∏_{p > 2 prime} (1 - 1 / (p - 1)²)`. -/
noncomputable def twinPrimeConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)

/-- Goldbach pair-moment constant `C = ∏_{p prime} (1 + 1 / (p - 1)³)`. -/
noncomputable def goldbachConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime}, (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3)

/-- Goldbach singular series `𝔖(n) = 2 C₂ ∏_{p ∣ n, p > 2} (p - 1) / (p - 2)`. -/
noncomputable def singularSeries (n : ℕ) : ℝ :=
  2 * twinPrimeConst *
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- Signed small-summand discrepancy `f(j) = (log h) 1_{P_h}(j) - D_W 1_{(j, W) = 1}` on `[1, h]`. -/
noncomputable def smallSummandError (h w : ℕ) (j : ℤ) : ℝ :=
  if 1 ≤ j ∧ j ≤ (h : ℤ) then
    let n : ℕ := j.toNat
    (if n ∈ oddPrimesUpTo h then Real.log (h : ℝ) else 0) -
    (if Nat.Coprime n (primorial w) then
      (primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)
     else 0)
  else 0

/-- Autocorrelation `C_v(d) = ∑_{j=1}^h v(j) v(j + d)`. -/
def autocorr (v : ℤ → ℝ) (h : ℕ) (d : ℤ) : ℝ :=
  ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), v j * v (j + d)

/-- Chebyshev `ψ(y; W, a) = ∑_{1 ≤ j ≤ ⌊y⌋₊, j ≡ a [MOD W]} Λ(j)`. -/
noncomputable def psiProg (y : ℝ) (W a : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun j => j % W = a % W),
    ArithmeticFunction.vonMangoldt j

/-- Explicit backward-window mean-square prime-counting hypothesis `(A.2)` on `(X, X + X^θ]`
with window `h = ⌊X^η⌋₊`. -/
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

/-- Explicit Tao–Teräväinen `U²[h]` uniformity hypothesis for `smallSummandError h w`. -/
def ShortGowersU2Uniformity : Prop :=
  ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ w : ℕ, 4 ≤ w → ∀ᶠ h : ℕ in Filter.atTop,
    ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      (autocorr (smallSummandError h w) h d) ^ 2 ≤
    C₀ * (h : ℝ) ^ 3 * ((Real.log (h : ℝ)) ^ (-c) + (w : ℝ) ^ (-c)) ^ 4

/-- Explicit Prachar dyadic integral mean-square hypothesis for `ψ(y; W, a)` under Dirichlet GRH. -/
def PracharMeanSquare : Prop :=
  ∀ W : ℕ, 1 ≤ W → ∃ C_W : ℝ, 0 < C_W ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x →
      ∑ a ∈ (Finset.range W).filter (fun a => Nat.Coprime a W),
        ∫ y in x..(2 * x),
          (psiProg (y + (h : ℝ)) W a - psiProg y W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 ≤
      C_W * x * (h : ℝ) * (Real.log ((W : ℝ) * x)) ^ 2

/-- Zero-density polynomial-length count exponent at real part `s` and length exponent `ν`,
taking the minimum over powers `k ∈ {1, …, 36}` of the Montgomery–Vaughan, Huxley, and
Guth–Maynard bounds (Appendix A / Appendix D). -/
noncomputable def zeroDensityCount (τ s ν : ℝ) : ℝ :=
  (List.range' 1 36).foldl (fun acc k =>
    let kr : ℝ := (k : ℝ)
    let off := min (τ + kr * (1 - 2 * s) * ν)
      (min (τ + kr * (4 - 6 * s) * ν)
        (max (kr * ((18 : ℝ) / 5 - 4 * s) * ν) (τ + kr * ((12 : ℝ) / 5 - 4 * s) * ν)))
    min acc (max (kr * (2 * (1 - s) * ν)) off)) τ

/-- Global fixed-conductor zero-density bound `min(12/5, 3/(2 - s)) * u * (1 - s)`. -/
noncomputable def zeroDensityGlobal (u s : ℝ) : ℝ :=
  min ((12 : ℝ) / 5) (3 / (2 - s)) * u * (1 - s)

/-- Raw zero-density exponent margin `2(1 - s) - n(s, ν) - m(s, ν)` for block exponent `θ`
and truncation height `u`. -/
noncomputable def zeroDensityMargin (θ u s ν : ℝ) : ℝ :=
  let d : ℝ := 1 - θ
  let n : ℝ := min (zeroDensityCount u s ν) (zeroDensityGlobal u s)
  let m : ℝ := min n (zeroDensityCount d s ν)
  2 * (1 - s) - n - m

/-- **Release-1 Root 1 (Theorem 1 & Representation-Count Corollary from `(A.2)` and `U²`).**
For every fixed `0 < θ ≤ 1` and `0 < η < θ`, under `BackwardWindowMeanSquare θ η` and
`ShortGowersU2Uniformity`, on every prescribed block `I = (X, X + X^θ]` with
`h = ⌊X^η⌋₊`, as `X → ∞`:
1. the pair moment `M(X; h)` converges to `goldbachConst`;
2. the exceptional even count `E(X; h)` satisfies `E(X; h) / X^θ → 0`;
3. the normalized `L²` discrepancy `‖(log X / K_h) G(·; h) - 𝔖‖_I² → 0`. -/
theorem goldbachSmallSummand_asymptotic_of_windowAndU2
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηθ : η < θ)
    (hWin : BackwardWindowMeanSquare θ η)
    (hU2 : ShortGowersU2Uniformity) :
    Filter.Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) ⌊X ^ η⌋₊)
      Filter.atTop (nhds goldbachConst) ∧
    Filter.Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ θ) ⌊X ^ η⌋₊ : ℝ) / X ^ θ)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun X : ℝ =>
        blockL2Sq X (X ^ θ) fun n =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
            (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n)
      Filter.atTop (nhds 0) := by
  sorry

/-- **Release-1 Root 2 (Prachar Mean-Square Corollary for `1 - θ < η < θ`).**
Under `PracharMeanSquare` and `ShortGowersU2Uniformity`, for every fixed `0 < θ ≤ 1` and
`1 - θ < η < θ`, the backward-window mean-square estimate `(A.2)` is discharged by
unit-interval discretization and prime-power removal, yielding `M(X; h) → C`,
`E(X; h) = o(X^θ)`, and `‖(log X / K_h) G(·; h) - 𝔖‖_I² → 0` on every prescribed block. -/
theorem goldbachSmallSummand_of_pracharMeanSquare
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η)
    (hηlo : 1 - θ < η) (hηθ : η < θ)
    (hPrachar : PracharMeanSquare)
    (hU2 : ShortGowersU2Uniformity) :
    Filter.Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) ⌊X ^ η⌋₊)
      Filter.atTop (nhds goldbachConst) ∧
    Filter.Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ θ) ⌊X ^ η⌋₊ : ℝ) / X ^ θ)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun X : ℝ =>
        blockL2Sq X (X ^ θ) fun n =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
            (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n)
      Filter.atTop (nhds 0) := by
  sorry

/-- **Release-1 Root 3 (Unconditional `0.3701` Zero-Density Exponent Certificate, Appendix D).**
At block exponent `θ = 3/4` and strict truncation height `u = 62991/100000` (certifying
`h = ⌊X^(3701/10000)⌋₊` with `d = 1/4`, `v = 62991/200000`), unconditionally:
1. the global parameter inequalities `u < θ`, `u + v < 1`, and `u + d + 2/50 < 1` hold;
2. for every real `s ∈ [1/2, 97/100]` and `ν ∈ [1/50, v]`, `0 < zeroDensityMargin θ u s ν`;
3. on the high strip `ν ∈ [1/50, v]`, there exist `k_u, k_d ∈ {1, …, 36}` such that
   `u ≤ k_u * (6 * (97/100) - 4) * ν`, `d ≤ k_d * (6 * (97/100) - 4) * ν`, and
   `((k_u + k_d : ℕ) : ℝ) * ν < 1`. -/
theorem zeroDensityExponent_certifies_03701 :
    let θ : ℝ := 3 / 4
    let u : ℝ := 62991 / 100000
    let d : ℝ := 1 - θ
    let v : ℝ := max d (u / 2)
    (u < θ ∧ u + v < 1 ∧ u + d + 2 * ((1 : ℝ) / 50) < 1) ∧
    (∀ s ν : ℝ, (1 : ℝ) / 2 ≤ s → s ≤ (97 : ℝ) / 100 →
      (1 : ℝ) / 50 ≤ ν → ν ≤ v → 0 < zeroDensityMargin θ u s ν) ∧
    (∀ ν : ℝ, (1 : ℝ) / 50 ≤ ν → ν ≤ v →
      ∃ k_u k_d : ℕ, 1 ≤ k_u ∧ k_u ≤ 36 ∧ 1 ≤ k_d ∧ k_d ≤ 36 ∧
        u ≤ (k_u : ℝ) * (6 * ((97 : ℝ) / 100) - 4) * ν ∧
        d ≤ (k_d : ℝ) * (6 * ((97 : ℝ) / 100) - 4) * ν ∧
        ((k_u + k_d : ℕ) : ℝ) * ν < 1) := by
  sorry

end Goldbach
