module
public import EulerDensityProduct
@[expose] public section

namespace PrimeShifts
open Finset

/-- A finite override preserves an absolutely convergent complex product,
including when original or replacement factors vanish. -/
theorem multipliable_finite_override (f g : ℕ → ℂ) (S : Finset ℕ)
    (hf : Summable (fun n => ‖f n - 1‖)) :
    Multipliable (fun n => if n ∈ S then g n else f n) := by
  classical
  have heq : (fun n => ‖f n - 1‖) =ᶠ[Filter.cofinite]
      (fun n => ‖(if n ∈ S then g n else f n) - 1‖) := by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with n hn
    have hn' : n ∉ S := hn
    simp only [hn', ↓reduceIte]
  have hsum : Summable (fun n => ‖(if n ∈ S then g n else f n) - 1‖) :=
    hf.congr_cofinite heq
  have hh := multipliable_one_add_of_summable hsum
  convert hh using 1
  funext n
  ring

/-- The full quotient product has summable deviations, including its finite
exceptional set. -/
theorem paperPrimeFactor_summable_deviation (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ)
    (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 ≤ (s i).re) :
    Summable (fun p => ‖paperPrimeFactor m h s p - 1‖) := by
  classical
  let S := (paperDiscriminant h).natAbs.primeFactors
  have hgood := goodPrimeFactor_summable_deviation m h s hshift hs
  apply hgood.congr_cofinite
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with p hp
  have hpS : p ∉ S := hp
  have hi := mem_paperExceptionalPrimes_iff h p
  by_cases hprime : p.Prime
  · have hdisc : ¬ (p : ℤ) ∣ paperDiscriminant h := by
      intro hd
      exact hpS (hi.mpr ⟨hprime, hd⟩)
    simp [goodPrimeFactor, paperPrimeFactor, hprime, hdisc]
  · simp [goodPrimeFactor, paperPrimeFactor, hprime]

/-- At selected primorial indices the source factor is one. -/
noncomputable def primorialDensityFactor (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (p : ℕ) : ℂ :=
  if p ∈ S then 1 else paperDensityFactor m h s p

/-- Its quotient retains the inverse comparison factor at selected indices;
no original source factor is divided out. -/
noncomputable def primorialQuotientFactor (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (p : ℕ) : ℂ :=
  if p ∈ S then (paperComparisonExtended m h s p)⁻¹ else paperPrimeFactor m h s p

/-- The modified quotient product converges for every finite selection,
including when the unmodified quotient contains zero factors. -/
theorem primorialQuotientFactor_multipliable (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ)
    (S : Finset ℕ) (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 ≤ (s i).re) :
    Multipliable (primorialQuotientFactor m h s S) := by
  exact multipliable_finite_override (paperPrimeFactor m h s)
    (fun p => (paperComparisonExtended m h s p)⁻¹) S
    (paperPrimeFactor_summable_deviation m h s hshift hs)

/-- Exact factorization for the primorial-modified density product, with no
nonvanishing assumption on its source or quotient factors. -/
theorem primorialDensityFactor_hasProd (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ)
    (S : Finset ℕ) (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 < (s i).re) :
    HasProd (primorialDensityFactor m h s S)
      ((∏' p : ℕ, primorialQuotientFactor m h s S p) *
        ∏ U ∈ shiftSubsetFamily h,
          (riemannZeta (1 + ∑ i ∈ U, s i)) ^ ((-1 : ℤ)^U.card)) := by
  classical
  have hH := (primorialQuotientFactor_multipliable m h s S hshift (fun i => (hs i).le)).hasProd
  have hV := paperComparisonExtended_hasProd m h s hs
  have hh := hH.mul hV
  convert hh using 1
  funext p
  by_cases hpS : p ∈ S
  · have hv : paperComparisonExtended m h s p ≠ 0 := by
      by_cases hp : p.Prime
      · have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        simpa [paperComparisonExtended, hp] using
          paperComparisonFactor_ne_zero m h p s hp2 (fun i => (hs i).le)
      · simp [paperComparisonExtended, hp]
    simp [primorialDensityFactor, primorialQuotientFactor, hpS, hv]
  · by_cases hp : p.Prime
    · have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hv := paperComparisonFactor_ne_zero m h p s hp2 (fun i => (hs i).le)
      simp [primorialDensityFactor, primorialQuotientFactor, paperDensityFactor,
        paperPrimeFactor, paperComparisonExtended, hpS, hp, hv]
    · simp [primorialDensityFactor, primorialQuotientFactor, paperDensityFactor,
        paperPrimeFactor, paperComparisonExtended, hpS, hp]

#print axioms paperPrimeFactor_summable_deviation
#print axioms multipliable_finite_override
#print axioms primorialQuotientFactor_multipliable
#print axioms primorialDensityFactor_hasProd
end PrimeShifts
