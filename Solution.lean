module
public import Goldbach.V1BundleGRH
public import Main
@[expose] public section

namespace Goldbach
open Filter Finset
open scoped Topology Classical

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
          atTop (𝓝 0)) :=
  theorem_1_power_cutoff_asymptotic_grh LFunction_eq_zero_re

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
        n + m < 2 * (1 - s) :=
  theorem_1_zero_density_open_range_margin_native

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
        atTop (𝓝 0)) :=
  theorem_2_logarithmic_cutoff_and_density_one_criterion_grh LFunction_eq_zero_re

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
            d ∣ n - p ∧ 2 ≤ d ∧ d < n - p)).card : ℝ) / (E.card : ℝ))) :=
  proposition_3_critical_cutoff_and_obstruction_rh riemannHypothesis

end Goldbach
