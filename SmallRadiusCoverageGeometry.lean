module
public import SmallRadiusCoverageExact
public import SmallRadiusFullSource
public import SmallRadiusBudget
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology

/-- The paper's quadratic radius and small primorial fit below every source
on the rounded full block for all sufficiently large logarithmic scales. -/
theorem small_radius_full_block_coverage (θ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : Finset ℤ) (D : ℤ),
      (D:ℝ) ≤ L^2 → (∀ a ∈ H, |a| ≤ D) →
      ∀ n ∈ roundedFullPrimes θ L,
        n ∈ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H ↔
        n ∈ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ)
          (H.filter (shiftGoodInClass (primorial (smallRadiusCutoff L))
            (n % primorial (smallRadiusCutoff L)))) := by
  filter_upwards [(Real.tendsto_exp_div_pow_atTop 3).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with L hexp hL H D hD hshift n hn
  have hLpos : 0 < L := by linarith
  have hpow : 0 < L^3 := pow_pos hLpos _
  have h2pow : 2*L^3 ≤ Real.exp L := (le_div_iff₀ hpow).mp hexp
  have hW := small_radius_primorial_le_cube L hL
  have hL2 : L^2 ≤ L^3 := by nlinarith [sq_nonneg (L-1)]
  have hX : Real.exp L ≤ (roundedFullX L:ℝ) := Nat.le_ceil _
  have hsum : ((primorial (smallRadiusCutoff L):ℝ) + (D:ℝ)) ≤ (roundedFullX L:ℝ) := by linarith
  have hsumint : ((primorial (smallRadiusCutoff L):ℤ) + D) ≤ (roundedFullX L:ℤ) := by exact_mod_cast hsum
  have hn' := hn
  simp only [roundedFullPrimes, primesInBlock, Finset.mem_filter, Finset.mem_Ioc] at hn'
  have hfloor : ⌊(roundedFullX L:ℝ)⌋₊ = roundedFullX L := by simp
  rw [hfloor] at hn'
  have hnint : (roundedFullX L:ℤ) < n := by exact_mod_cast hn'.1.1
  exact coverage_filter_good_of_source_gap _ _ H _ _ n D (primorial_pos _) rfl (lt_of_le_of_lt hsumint hnint) hshift

#print axioms small_radius_full_block_coverage
end PrimeShifts
