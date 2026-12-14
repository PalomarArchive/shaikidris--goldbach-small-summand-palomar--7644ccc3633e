module
public import MomentClassProbability
@[expose] public section
namespace PrimeShifts
open Finset

/-- Each singular factor is the reduced-class local probability times its
independent-density correction, including when that probability is zero. -/
theorem singular_factor_eq_reduced_probability {m : ℕ} (h : Fin m → ℤ)
    (p : ℕ) (hp : p.Prime) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    singularPrimeFactor m h p =
      (((allowedZMod h p).card : ℂ) / ((p:ℂ)-1)) *
        ((p:ℂ) / ((p:ℂ)-1)) ^ ((shiftValues h).card) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpm : (p:ℂ) - 1 ≠ 0 := by
    have hn : p ≠ 1 := hp.ne_one
    exact sub_ne_zero.mpr (by exact_mod_cast hn)
  have hbase : 1 - 1 / (p:ℂ) = ((p:ℂ)-1) / (p:ℂ) := by
    field_simp
  rw [singular_factor_eq_allowed_density h p hp, hbase, pow_succ, div_pow]
  have hpm' : (-1 + (p:ℂ)) ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using hpm
  field_simp
  ring_nf
  simp [← mul_pow, hpm']

#print axioms singular_factor_eq_reduced_probability
end PrimeShifts
