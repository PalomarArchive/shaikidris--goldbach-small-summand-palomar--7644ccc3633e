module
public import GoldbachCriticalCount
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open scoped Topology Classical

/-- Any prime cutoff bounded by a fixed multiple of log X log log X
leaves a fixed positive fraction of even endpoints without an odd-prime
complement. -/
theorem critical_cutoff_positive_miss (θ A : ℝ)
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
      let P := (Nat.primesLE h).filter (fun p => p % 2 = 1)
      let E := (Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊).filter (fun n => n % 2 = 0)
      ε ≤ (((E.filter (fun n => ∀ p ∈ P, ∃ d : ℕ,
        d ∣ n-p ∧ 2 ≤ d ∧ d < n-p)).card:ℝ)/(E.card:ℝ)) := by
  classical
  obtain ⟨ε,hε,hobs⟩ := hobs
  refine ⟨ε,hε,?_⟩
  filter_upwards [hobs,Real.tendsto_log_atTop.eventually (critical_cutoff_prime_count A hA)] with x hx hc
  intro y hy hyx h hh
  let L := Real.log x
  let U := A*L*Real.log L
  let P := (Nat.primesLE h).filter (fun p => p % 2 = 1)
  have hfloor : h ≤ ⌊U⌋₊ := Nat.le_floor hh
  have hradius : ⌊U⌋₊ ≤ ⌊L^2⌋₊ := Nat.floor_mono hc.1
  have hP : ∀ p ∈ P, p ≤ ⌊L^2⌋₊ ∧ p % 2 = 1 := by
    intro p hp
    obtain ⟨hp,hod⟩ := Finset.mem_filter.mp hp
    exact ⟨((Nat.mem_primesLE.mp hp).1.trans hfloor).trans hradius,hod⟩
  have hcard : (P.card:ℝ) ≤ (2*A)*L := by
    have hcard1 : P.card ≤ (Nat.primesLE h).card := Finset.card_filter_le _ _
    have hcount : (Nat.primeCounting h : ℝ) ≤ Nat.primeCounting ⌊U⌋₊ := by
      exact_mod_cast Nat.monotone_primeCounting hfloor
    have hcard1' : P.card ≤ Nat.primeCounting h := by
      simpa only [Nat.primesLE_card_eq_primeCounting] using hcard1
    have hcardReal : (P.card:ℝ) ≤ (Nat.primeCounting h:ℝ) := by exact_mod_cast hcard1'
    exact hcardReal.trans (hcount.trans hc.2)
  exact hx y hy hyx P hP hcard

#print axioms critical_cutoff_positive_miss
end GoldbachEvenClasses
