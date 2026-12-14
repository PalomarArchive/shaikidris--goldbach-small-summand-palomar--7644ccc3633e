module
public import ProgressionCounting
public import ProgressionTotientRatio
@[expose] public section
namespace PrimeShifts
open Finset

/-- Elementary pointwise envelope for a prime-progression discrepancy. It
uses only interval counting and the totient ratio, not distribution of primes. -/
theorem prime_residue_error_pointwise :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y K q a : ℕ) (P : Finset ℕ) (z : ℝ),
      2 ≤ K → 1 ≤ Real.log K → 1 ≤ z → Real.log K ≤ z →
      Real.log (X+Y) ≤ z → 0 < q → q ≤ K → q ≤ Y →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y) →
      |logPrimeResidue P q a - (Y:ℝ)/(Nat.totient q:ℝ)| ≤
        (C*(Y:ℝ)*z^2)/(q:ℝ) := by
  obtain ⟨C,hC,hphi⟩ := totient_ratio_polylog
  refine ⟨3+C,by linarith,?_⟩
  intro X Y K q a P z hK hlog hz hlogz htop hq hqK hqY hP
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hYR : 0 ≤ (Y:ℝ) := by positivity
  have hYq : (1:ℝ) ≤ (Y:ℝ)/(q:ℝ) := (one_le_div hqR).2 (by exact_mod_cast hqY)
  have hz0 : 0 ≤ z := by linarith
  have hz2 : z ≤ z^2 := by nlinarith
  have htop0 : 0 ≤ Real.log (X+Y) := by simpa using Real.log_natCast_nonneg (X+Y)
  have hcount : ((Y/q+2:ℕ):ℝ) ≤ 3*((Y:ℝ)/(q:ℝ)) := by
    have hd : ((Y/q:ℕ):ℝ) ≤ (Y:ℝ)/(q:ℝ) := Nat.cast_div_le
    push_cast
    linarith
  have hprime := logPrimeResidue_le_interval_count X Y q a hq P hP
  have hprime0 : 0 ≤ logPrimeResidue P q a := by
    unfold logPrimeResidue
    apply Finset.sum_nonneg
    intro p hp
    exact Real.log_natCast_nonneg p
  have hprime' : logPrimeResidue P q a ≤ 3*((Y:ℝ)/(q:ℝ))*z^2 := by
    calc
      _ ≤ ((Y/q+2:ℕ):ℝ) * Real.log (X+Y) := hprime
      _ ≤ (3*((Y:ℝ)/(q:ℝ))) * z := by
        exact mul_le_mul hcount htop htop0 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hz2 (by positivity)
  have hratio := hphi K q hK hlog hq hqK
  have hlog0 : 0 ≤ Real.log K := by linarith
  have hlogpow : (Real.log K)^2 ≤ z^2 := pow_le_pow_left₀ hlog0 hlogz 2
  have hratio' : (q:ℝ)/(Nat.totient q:ℝ) ≤ C*z^2 :=
    hratio.trans (mul_le_mul_of_nonneg_left hlogpow hC)
  have hphi0 : 0 < (Nat.totient q:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have htarget : (Y:ℝ)/(Nat.totient q:ℝ) ≤ ((Y:ℝ)/(q:ℝ))*(C*z^2) := by
    have hh := mul_le_mul_of_nonneg_left hratio' (div_nonneg hYR hqR.le)
    convert hh using 1 <;> field_simp <;> ring
  apply (abs_sub (logPrimeResidue P q a) ((Y:ℝ)/(Nat.totient q:ℝ))).trans
  rw [abs_of_nonneg hprime0, abs_of_nonneg (div_nonneg hYR hphi0.le)]
  calc
    _ ≤ 3*((Y:ℝ)/(q:ℝ))*z^2 + ((Y:ℝ)/(q:ℝ))*(C*z^2) := add_le_add hprime' htarget
    _ = _ := by ring

#print axioms prime_residue_error_pointwise
end PrimeShifts
