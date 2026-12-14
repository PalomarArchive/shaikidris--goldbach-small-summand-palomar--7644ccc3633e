module
public import MomentHitCoverage
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff Topology

/-- A weighted prime-mass upper bound and a common logarithmic scale give
a uniform bound on each normalized prime atom. -/
theorem normalized_log_prime_atom_bound (P : Finset ℕ) (Y L A B : ℝ)
    (hY : 0 < Y) (hB : 0 ≤ B)
    (hlower : ∀ n ∈ P, L ≤ Real.log n)
    (hupper : ∀ n ∈ P, Real.log n ≤ B * L)
    (hmass : ∑ n ∈ P, Real.log n ≤ A * Y) :
    ∀ n ∈ P, Real.log n / Y ≤ (A*B) / P.card := by
  classical
  intro n hn
  have hcard : (0:ℝ) < P.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨n,hn⟩
  have hcount : (P.card:ℝ) * L ≤ A*Y := by
    calc
      (P.card:ℝ) * L = ∑ _n ∈ P, L := by simp
      _ ≤ ∑ n ∈ P, Real.log n := Finset.sum_le_sum hlower
      _ ≤ A*Y := hmass
  have hm := mul_le_mul_of_nonneg_left (hupper n hn) hcard.le
  have hb := mul_le_mul_of_nonneg_left hcount hB
  apply (div_le_div_iff₀ hY hcard).2
  nlinarith

theorem prime_miss_moments_of_log_mass
    (x y L Y : ℝ) (H : Finset ℤ) (M : ℕ) (w χ : ℝ → ℝ)
    (target : ℤ → ℕ → ℕ) (gap fourth scale A B : ℝ) (hB : 0 ≤ B)
    (hY : 0 < Y)
    (hprime : ∀ n ∈ primesInBlock x y, 1 ≤ n)
    (hlower : ∀ n ∈ primesInBlock x y, scale ≤ Real.log n)
    (hupper : ∀ n ∈ primesInBlock x y, Real.log n ≤ B * scale)
    (hmass : ∑ n ∈ primesInBlock x y, Real.log n ≤ A * Y)
    (htarget : ∀ n ∈ primesInBlock x y, ∀ a ∈ H, (n:ℤ) + a = (target a n:ℤ))
    (hgap : gap ≤
      (∑ n ∈ primesInBlock x y, Real.log n * (fullSimplexDivisorWeight n M w χ L H)^2) / Y -
      (∑ n ∈ primesInBlock x y, Real.log n *
        (((H.filter (fun a => (target a n).Prime)).card:ℕ):ℝ) *
        (fullSimplexDivisorWeight n M w χ L H)^2) / Y)
    (hfourth : (∑ n ∈ primesInBlock x y,
      Real.log n * (fullSimplexDivisorWeight n M w χ L H)^4) / Y ≤ fourth) :
    PrimeMissMoments x y H gap fourth (A*B) := by
  apply prime_miss_moments_of_shifted_targets x y L Y H M w χ target gap fourth (A*B)
    hY hprime ?_ htarget hgap hfourth
  exact normalized_log_prime_atom_bound (primesInBlock x y) Y scale A B hY hB hlower hupper hmass

#print axioms normalized_log_prime_atom_bound
#print axioms prime_miss_moments_of_log_mass
end PrimeShifts
