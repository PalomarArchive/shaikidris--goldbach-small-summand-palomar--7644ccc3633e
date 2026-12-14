module
public import DivisorCorrelation
@[expose] public section
namespace PrimeShifts
open Finset

/-- An interval of length Y contains at most Y/q+2 integers in any fixed
residue class modulo q. -/
theorem residue_interval_card_le (X Y q a : ℕ) (hq : 0 < q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, X ≤ p ∧ p ≤ X+Y) :
    (P.filter (fun p => p % q = a)).card ≤ Y/q+2 := by
  classical
  let S := P.filter (fun p => p % q = a)
  let key : ℕ → ℕ := fun p => p/q-X/q
  have hmaps : Set.MapsTo key (↑S : Set ℕ) (↑(Finset.range (Y/q+2)) : Set ℕ) := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hpbound := hP p hpP
    have hpdiv : p/q ≤ (X+Y)/q := Nat.div_le_div_right hpbound.2
    have hdiv : (X+Y)/q ≤ X/q + (Y/q+1) := by
      simpa [Nat.add_assoc] using Nat.add_div_le_div_add_div_add_one X Y q
    have hdiff : p/q-X/q ≤ Y/q+1 := Nat.sub_le_of_le_add (by simpa [Nat.add_comm] using hpdiv.trans hdiv)
    apply Finset.mem_range.mpr
    dsimp [key]
    exact hdiff.trans_lt (Nat.lt_succ_self _)
  have hinj : Set.InjOn key (↑S : Set ℕ) := by
    intro p hp r hr heq
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hrP : r ∈ P := (Finset.mem_filter.mp hr).1
    have hpd : X/q ≤ p/q := Nat.div_le_div_right (hP p hpP).1
    have hrd : X/q ≤ r/q := Nat.div_le_div_right (hP r hrP).1
    have hdiv : p/q = r/q := by dsimp [key] at heq; omega
    have hmod : p%q = r%q := by
      exact ((Finset.mem_filter.mp hp).2).trans ((Finset.mem_filter.mp hr).2).symm
    have hpdecomp := Nat.mod_add_div p q
    have hrdecomp := Nat.mod_add_div r q
    rw [hdiv,hmod] at hpdecomp
    exact hpdecomp.symm.trans hrdecomp
  have hc := Finset.card_le_card_of_injOn key hmaps hinj
  simpa [S] using hc

/-- Trivial pointwise bound for the logarithmically weighted prime residue
sum, before applying the totient-ratio estimate. -/
theorem logPrimeResidue_le_interval_count (X Y q a : ℕ) (hq : 0 < q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y) :
    logPrimeResidue P q a ≤ ((Y/q+2:ℕ):ℝ) * Real.log (X+Y) := by
  classical
  have hcount := residue_interval_card_le X Y q a hq P (fun p hp => ⟨(hP p hp).2.1,(hP p hp).2.2⟩)
  have hlog0 : 0 ≤ Real.log (X+Y) := by simpa using Real.log_natCast_nonneg (X+Y)
  unfold logPrimeResidue
  calc
    _ ≤ ∑ _p ∈ P.filter (fun p => p % q = a), Real.log (X+Y) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      exact Real.log_le_log (by exact_mod_cast (hP p hpP).1.pos) (by exact_mod_cast (hP p hpP).2.2)
    _ = ((P.filter (fun p => p % q = a)).card:ℝ) * Real.log (X+Y) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hlog0

#print axioms logPrimeResidue_le_interval_count

#print axioms residue_interval_card_le
end PrimeShifts
