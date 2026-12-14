module
public import GoldbachCriticalConditional
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open scoped Topology Classical

/-- Above the small boundary cases, subtracting two from an even number
cannot produce a prime. -/
theorem even_sub_two_not_prime (n : ℕ) (he : n % 2 = 0) (hn : 6 ≤ n) :
    ¬ (n-2).Prime := by
  intro hp
  rcases hp.eq_two_or_odd with heq | hodd <;> omega

/-- Extending the odd-prime miss event by the prime 2 does not lose any
endpoints in a sufficiently large even block. -/
theorem critical_cutoff_all_prime_miss_of_obstruction (θ A : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 0 < A)
    (hobs : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      x^θ ≤ y → y ≤ x → ∀ P : Finset ℕ,
        (∀ p ∈ P, p ≤ ⌊(Real.log x)^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ (2*A)*Real.log x →
        let E := (Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter (fun n => n % 2 = 0)
        ε ≤ (((E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ,
          d ∣ n-p ∧ 2 ≤ d ∧ d < n-p)).card:ℝ)/(E.card:ℝ))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      x^θ ≤ y → y ≤ x → ∀ h : ℕ,
      (h:ℝ) ≤ A*Real.log x*Real.log (Real.log x) →
      let E := (Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter (fun n => n % 2 = 0)
      ε ≤ (((E.filter (fun n => ∀ p ∈ Nat.primesLE h, ¬ (n-p).Prime)).card:ℝ)/(E.card:ℝ)) := by
  obtain ⟨ε,hε,hmiss⟩ := critical_cutoff_positive_miss θ A hθ hθ1 hA hobs
  refine ⟨ε,hε,?_⟩
  filter_upwards [hmiss,eventually_ge_atTop (6:ℝ)] with x hm hx
  intro y hy hyx h hh
  let E := (Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter (fun n => n % 2 = 0)
  let P := (Nat.primesLE h).filter (fun p => p % 2 = 1)
  have hsub : E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ, d ∣ n-p ∧ 2 ≤ d ∧ d < n-p) ⊆
      E.filter (fun n => ∀ p ∈ Nat.primesLE h, ¬ (n-p).Prime) := by
    intro n hn
    obtain ⟨hnE, hnP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hneven⟩ := Finset.mem_filter.mp hnE
    have hfloor : 6 ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hn6 : 6 ≤ n := le_trans hfloor (Nat.le_of_lt (Finset.mem_Ioc.mp hnI).1)
    apply Finset.mem_filter.mpr
    refine ⟨hnE,?_⟩
    intro p hp
    have hpprime := (Nat.mem_primesLE.mp hp).2
    rcases hpprime.eq_two_or_odd with htwo | hodd
    · subst p
      exact even_sub_two_not_prime n hneven hn6
    · obtain ⟨d,hd,hd2,hdlt⟩ := hnP p (Finset.mem_filter.mpr ⟨hp,hodd⟩)
      intro hprime
      rcases hprime.eq_one_or_self_of_dvd d hd with h | h <;> omega
  have hcard : ((E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ, d ∣ n-p ∧ 2 ≤ d ∧ d < n-p)).card:ℝ) ≤
      ((E.filter (fun n => ∀ p ∈ Nat.primesLE h, ¬ (n-p).Prime)).card:ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact (hm y hy hyx h hh).trans (div_le_div_of_nonneg_right hcard (by positivity))

#print axioms even_sub_two_not_prime
#print axioms critical_cutoff_all_prime_miss_of_obstruction
end GoldbachEvenClasses
