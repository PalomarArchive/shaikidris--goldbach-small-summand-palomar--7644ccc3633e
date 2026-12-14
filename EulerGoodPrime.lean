module
public import EulerActualFactors
@[expose] public section

namespace PrimeShifts
open Finset

/-- Nonempty coordinate subsets occupying the same nonzero residue class. -/
noncomputable def residueSubsetFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (p : ℕ) : Finset (Finset ι) :=
  (Finset.univ : Finset ι).powerset.filter fun B =>
    ∃ i ∈ B, h i % (p : ℤ) ≠ 0 ∧ ∀ j ∈ B, h j % (p : ℤ) = h i % (p : ℤ)

/-- Nonempty coordinate subsets occupying one integer shift. -/
noncomputable def shiftSubsetFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) : Finset (Finset ι) :=
  (Finset.univ : Finset ι).powerset.filter fun B =>
    ∃ i ∈ B, ∀ j ∈ B, h j = h i

/-- At a good prime the exact density subsets are precisely those appearing
in the integer-shift comparison factor. -/
theorem residueSubsetFamily_eq_shiftSubsetFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (p : ℕ) (hnonzero : ∀ i, h i % (p : ℤ) ≠ 0)
    (hseparate : ∀ i j, h i % (p : ℤ) = h j % (p : ℤ) ↔ h i = h j) :
    residueSubsetFamily h p = shiftSubsetFamily h := by
  classical
  ext B
  simp only [residueSubsetFamily, shiftSubsetFamily, mem_filter, mem_powerset,
    subset_univ, true_and]
  exact goodPrime_allowed_iff_sameShift h p B hnonzero hseparate

/-- The local source factor written using the manuscript's sum over prime
powers agrees exactly with the product-of-coordinate representation. -/
theorem primeSourceFamily_as_sumPrimePowers {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (s : ι → ℂ) (q : ℝ) (hq : 0 < q) :
    primeSourceFamily T (fun i => (q : ℂ) ^ (-s i)) q =
      1 + (∑ U ∈ T, (-1 : ℂ)^U.card * (q : ℂ)^(-(∑ i ∈ U, s i))) /
        ((q : ℂ) - 1) := by
  unfold primeSourceFamily
  congr 2
  apply Finset.sum_congr rfl
  intro U hU
  rw [primePower_prod U s q hq]

/-- Good-prime comparison with the density family and shift comparison family
independently defined, uniformly on the closed right half-plane. -/
theorem goodPrime_factor_quotient_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℤ) (p : ℕ) (s : ι → ℂ) (hp : 2 ≤ (p : ℝ))
    (hnonzero : ∀ i, h i % (p : ℤ) ≠ 0)
    (hseparate : ∀ i j, h i % (p : ℤ) = h j % (p : ℤ) ↔ h i = h j)
    (hs : ∀ i, 0 ≤ (s i).re) :
    let T := shiftSubsetFamily h
    let O := T.filter (fun U => ¬Even U.card)
    let E := T.filter (fun U => Even U.card)
    let z := fun i => ((p : ℝ) : ℂ) ^ (-s i)
    let Z := fun U : Finset ι => ∏ i ∈ U, z i
    let C := (O.card : ℝ)^2 * 2^O.card +
      (E.card : ℝ)^2 * 2^E.card +
      ((O.card : ℝ) + E.card) * ((E.card : ℝ) + (E.card : ℝ)^2 * 2^E.card)
    ‖primeSourceFamily (residueSubsetFamily h p) z (p : ℝ) /
      localComparison O E Z (p : ℝ) - 1‖ ≤
      ((2 * T.card + C * 2^E.card) * 2^(O.card + E.card)) / (p : ℝ)^2 := by
  rw [residueSubsetFamily_eq_shiftSubsetFamily h p hnonzero hseparate]
  exact primePower_family_quotient_error (shiftSubsetFamily h) s (p : ℝ) hp hs

#print axioms goodPrime_factor_quotient_error
#print axioms residueSubsetFamily_eq_shiftSubsetFamily
#print axioms primeSourceFamily_as_sumPrimePowers
end PrimeShifts
