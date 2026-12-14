module
public import Goldbach.PowerCutoffRangeGRH
public import Goldbach.TheoremTwoElementaryGRH
public import Goldbach.PairAnalyticSupplyRH
public import Goldbach.PairCutoffProportion
public import Goldbach.PaperObstruction
public import GoldbachCriticalFinal
public import GoldbachLimitUnified
@[expose] public section

/-!
# Native GRH Bundle for Goldbach Small-Summand v1

Bundles all four main theorems before discharging `DirichletGRH` and
`RiemannHypothesis` from the shared `GRH` module in `Solution.lean`.
-/

namespace Goldbach
open Filter Finset
open scoped Topology Classical

/-- Native bundle for Theorem 1 (`2/3 < θ < 1`, `1/3 < η < min(θ, 3/4)` plus
the approaching-limit `1/3 + ε(X)` corollary) under `DirichletGRH`. -/
theorem theorem_1_power_cutoff_asymptotic_grh (hg : PrimeShifts.DirichletGRH) :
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
          atTop (𝓝 0)) :=
  ⟨fun _ _ hθ hθ' hη hηθ hη34 => goldbachSmallSummand_asymptotic_range_grh hg hθ hθ' hη hηθ hη34,
   fun _ hθ hθ' => goldbachSmallSummand_approaching_oneThird_grh hg hθ hθ'⟩

/-- Unconditional (non-GRH) open-range zero-density margin for every `η > 37/100`
and all polynomial-length regimes `z ≤ ν ≤ 63/200`. -/
theorem theorem_1_zero_density_open_range_margin_native :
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
        n + m < 2 * (1 - s) :=
  fun η z hη hz => GoldbachLimit.headline_all_lengths_margin η z hη hz

/-- Native bundle for Theorem 2 (`1/2 < θ ≤ 1`, `θ/4` lower fraction and `4 C / θ`
pair-moment upper bound, including `3/16` at `θ = 3/4` and `1/4` at `θ = 1`)
plus Proposition C.1 (density-one criterion) under `DirichletGRH`. -/
theorem theorem_2_logarithmic_cutoff_and_density_one_criterion_grh (hg : PrimeShifts.DirichletGRH) :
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
        atTop (𝓝 0)) :=
  ⟨fun _ h t hθ hθle hlarge hcap ht htSmall =>
      logarithmicCutoff_quarter_bounds_grh hg hθ hθle h t hlarge hcap ht htSmall,
   fun _ h t hθ hθle hlarge hcap ht htSmall hM =>
      logarithmicCutoff_density_one_criterion_grh hg hθ hθle h t hlarge hcap ht htSmall hM⟩

/-- Native bundle for Proposition 3 (subcritical vanishing, two-sided critical
fractions under RH, universal critical-cutoff positive miss and density-one
necessity across all `0 < θ ≤ 1`, and adaptive small-summand composite
obstruction). -/
theorem proposition_3_critical_cutoff_and_obstruction_rh (hrh : RiemannHypothesis) :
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
            d ∣ n - p ∧ 2 ≤ d ∧ d < n - p)).card : ℝ) / (E.card : ℝ))) :=
  ⟨fun h hsub => subcriticalCutoff_representedFraction_tendsto_zero h hsub,
   fun c hc => criticalCutoff_twoFractions_rh hrh c hc,
   fun θ A hθ hθ1 hA => GoldbachEvenClasses.repository_critical_cutoff_positive_miss θ A hθ hθ1 hA,
   fun θ Y H hθ hθ1 hY hzero =>
     GoldbachEvenClasses.repository_density_one_forces_cutoff_divergence θ hθ hθ1 Y H hY hzero,
   fun θ C hθ hθ1 hC => GoldbachEvenClasses.manuscript_real_composite_obstruction θ C hθ hθ1 hC⟩

end Goldbach
