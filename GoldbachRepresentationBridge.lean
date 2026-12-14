module
public import GoldbachCriticalDensity
public import Goldbach.Definitions
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open scoped Topology Classical

/-- On even endpoints above the boundary cases, the all-prime miss event
is exactly zero in the existing Release-1 representation count. -/
theorem all_prime_miss_iff_smallGoldbach_zero (h n : ℕ)
    (he : n % 2 = 0) (hn : 6 ≤ n) :
    (∀ p ∈ Nat.primesLE h, ¬ (n-p).Prime) ↔ Goldbach.smallGoldbachCount h n = 0 := by
  classical
  constructor
  · intro hmiss
    unfold Goldbach.smallGoldbachCount
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro p hpOdd
    rintro ⟨_,hcomp⟩
    have hpOdd' := Finset.mem_filter.mp hpOdd
    have hpRange := Finset.mem_Icc.mp hpOdd'.1
    have hpLE : p ∈ Nat.primesLE h := Nat.mem_primesLE.mpr ⟨hpRange.2,hpOdd'.2⟩
    exact hmiss p hpLE hcomp
  · intro hzero p hp hcomp
    have hp' := Nat.mem_primesLE.mp hp
    rcases hp'.2.eq_two_or_odd with htwo | hodd
    · subst p
      exact even_sub_two_not_prime n he hn hcomp
    · have hp3 : 3 ≤ p := by have htwo := hp'.2.two_le; omega
      have hpn : p ≤ n := by have htwo := hcomp.two_le; omega
      have hmem : p ∈ ((Goldbach.oddPrimesUpTo h).filter fun q => q ≤ n ∧ (n-q).Prime) := by
        apply Finset.mem_filter.mpr
        refine ⟨?_,hpn,hcomp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3,hp'.1⟩,hp'.2⟩
      have hempty : ((Goldbach.oddPrimesUpTo h).filter fun q => q ≤ n ∧ (n-q).Prime) = ∅ :=
        Finset.card_eq_zero.mp hzero
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem

/-- The explicit miss fraction agrees with the repository's exception count
on every sufficiently large real block. -/
theorem critical_miss_fraction_eq_repository (x y : ℝ) (h : ℕ) (hx : 6 ≤ x) :
    criticalGoldbachMissFraction x y h =
      (Goldbach.exceptionalEvenCount x y h:ℝ)/(Goldbach.evenBlock x y).card := by
  classical
  let E := (Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter (fun n => n % 2 = 0)
  have hE : E = Goldbach.evenBlock x y := by
    ext n
    simp [E,Goldbach.evenBlock,Goldbach.intBlock,Nat.even_iff]
  have hgood : E.filter (fun n => ∀ p ∈ Nat.primesLE h, ¬ (n-p).Prime) =
      (Goldbach.evenBlock x y).filter (fun n => Goldbach.smallGoldbachCount h n = 0) := by
    rw [← hE]
    apply Finset.filter_congr
    intro n hn
    obtain ⟨hnI,he⟩ := Finset.mem_filter.mp hn
    have hfloor : 6 ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hn6 : 6 ≤ n := le_trans hfloor (Nat.le_of_lt (Finset.mem_Ioc.mp hnI).1)
    exact all_prime_miss_iff_smallGoldbach_zero h n he hn6
  simp only [criticalGoldbachMissFraction,Goldbach.exceptionalEvenCount]
  change ((E.filter (fun n => ∀ p ∈ Nat.primesLE h, ¬ (n-p).Prime)).card:ℝ)/(E.card:ℝ) = _
  rw [hgood,hE]

#print axioms all_prime_miss_iff_smallGoldbach_zero
#print axioms critical_miss_fraction_eq_repository
end GoldbachEvenClasses
