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
# Shared Definitions for Goldbach Small-Summand Formalization (Release 1)

Matches `Challenge.lean` verbatim so `Solution.lean` satisfies `comparator.json`
with zero definition holes (`"definition_names": []`).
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

end Goldbach
