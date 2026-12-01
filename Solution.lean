module
public import Goldbach.Definitions
public import Goldbach.Theorem1Assembly
public import Goldbach.PracharReduction
public import Goldbach.Certificate03701
@[expose] public section

/-!
# Palomar Solution Module: Goldbach Small-Summand Representations (Release 1)

Supplies all three Release-1 declarations selected by `comparator.json` with
identical types to `Challenge.lean`, zero `sorry`, zero `native_decide`, and
standard axioms `{propext, Classical.choice, Quot.sound}` only.
-/

namespace Goldbach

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
      Filter.atTop (nhds 0) :=
  goldbachSmallSummand_asymptotic_of_windowAndU2_proved hθ0 hθ1 hη0 hηθ hWin hU2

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
      Filter.atTop (nhds 0) :=
  goldbachSmallSummand_of_pracharMeanSquare_proved hθ0 hθ1 hη0 hηlo hηθ hPrachar hU2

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
        ((k_u + k_d : ℕ) : ℝ) * ν < 1) :=
  zeroDensityExponent_certifies_03701_proved

end Goldbach
