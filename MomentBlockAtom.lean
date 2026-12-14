module
public import MomentPrimeAtom
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff Topology

/-- In a block of length at most its starting point, every prime has a
logarithmic weight between log X and twice log X. -/
theorem prime_block_log_bounds (X Y : ℝ) (hX : 2 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (n : ℕ) (hn : n ∈ primesInBlock X Y) :
    Real.log X ≤ Real.log n ∧ Real.log n ≤ 2 * Real.log X := by
  have hh := hn
  simp only [primesInBlock, Finset.mem_filter, Finset.mem_Ioc] at hh
  have hloN := hh.1.1
  have hhiN := hh.1.2
  have hlo : (⌊X⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hloN
  have hhi : (n:ℝ) ≤ ⌊X+Y⌋₊ := by exact_mod_cast hhiN
  have hnlo : X ≤ (n:ℝ) := by linarith [Nat.lt_floor_add_one X]
  have hnhi : (n:ℝ) ≤ 2*X := by linarith [Nat.floor_le (show 0 ≤ X+Y by linarith)]
  have hXpos : 0 < X := by linarith
  have hnpos : (0:ℝ) < n := lt_of_lt_of_le hXpos hnlo
  have h2 : Real.log (2:ℝ) ≤ Real.log X := Real.log_le_log (by norm_num) hX
  constructor
  · exact Real.log_le_log hXpos hnlo
  · calc
      Real.log n ≤ Real.log (2*X) := Real.log_le_log hnpos hnhi
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) (ne_of_gt hXpos)
      _ ≤ 2 * Real.log X := by linarith

/-- The modulus-one progression error directly supplies the logarithmic
prime-mass upper bound when that error is at most the interval length. -/
theorem log_prime_mass_upper_of_modulus_one (P : Finset ℕ) (Y E : ℝ)
    (hE : E ≤ Y) (herr : |logPrimeResidue P 1 0 - Y| ≤ E) :
    ∑ n ∈ P, Real.log n ≤ 2*Y := by
  have heq : logPrimeResidue P 1 0 = ∑ n ∈ P, Real.log n := by
    simp [logPrimeResidue, Nat.mod_one]
  rw [heq] at herr
  linarith [(abs_le.mp herr).2]

/-- For short blocks, modulus-one distribution bounds each normalized
logarithmic prime atom by four times the uniform prime mass. -/
theorem prime_block_atom_bound_of_modulus_one (X Y E : ℝ)
    (hX : 2 ≤ X) (hY : 0 < Y) (hYX : Y ≤ X)
    (hE : E ≤ Y) (herr : |logPrimeResidue (primesInBlock X Y) 1 0 - Y| ≤ E) :
    ∀ n ∈ primesInBlock X Y, Real.log n / Y ≤ 4 / (primesInBlock X Y).card := by
  have hm := log_prime_mass_upper_of_modulus_one (primesInBlock X Y) Y E hE herr
  have hl : ∀ n ∈ primesInBlock X Y, Real.log X ≤ Real.log n :=
    fun n hn => (prime_block_log_bounds X Y hX hY.le hYX n hn).1
  have hu : ∀ n ∈ primesInBlock X Y, Real.log n ≤ 2 * Real.log X :=
    fun n hn => (prime_block_log_bounds X Y hX hY.le hYX n hn).2
  have ha := normalized_log_prime_atom_bound (primesInBlock X Y) Y (Real.log X) 2 2 hY (by norm_num) hl hu hm
  norm_num at ha ⊢
  exact ha

#print axioms prime_block_log_bounds
#print axioms log_prime_mass_upper_of_modulus_one
#print axioms prime_block_atom_bound_of_modulus_one
end PrimeShifts
