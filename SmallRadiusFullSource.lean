module
public import SmallRadiusFullMoment
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- On a rounded full block, the source primes exceed the divisor cutoff
and every shift bounded by a quadratic radius gives a positive target. -/
theorem rounded_full_block_source_properties
    (θ σ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hσ : σ ≤ 1)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ)
    (hN : ∀ᶠ L : ℝ in atTop, ((N L*N L:ℕ):ℝ) ≤ Real.exp (σ*L))
    (hD : ∀ᶠ L : ℝ in atTop, (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ J L, |a| ≤ D L) :
    ∀ᶠ L : ℝ in atTop,
      0 < (roundedFullY θ L:ℝ) ∧
      (∀ p ∈ roundedFullPrimes θ L, p.Prime ∧ N L*N L < p) ∧
      (∀ p ∈ roundedFullPrimes θ L, ∀ a ∈ J L, 0 < (p:ℤ)+a) := by
  filter_upwards [hN,hD,rounded_exponential_source_conditions θ hθ hθ1,
    (Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with L hN hD hs hexp hL
  obtain ⟨_,_,_,hY⟩ := hs
  have hLpos : 0 < L := by linarith
  have hLsq : L^2 ≤ Real.exp L := (one_le_div (pow_pos hLpos 2)).mp hexp
  have hσL : σ*L ≤ L := by nlinarith
  have hNexp : ((N L*N L:ℕ):ℝ) ≤ Real.exp L := hN.trans (Real.exp_le_exp.mpr hσL)
  have hceil : Real.exp L ≤ (roundedFullX L:ℝ) := Nat.le_ceil _
  have hYpos : 0 < (roundedFullY θ L:ℝ) := by
    change 0 < (⌊Real.exp (θ*L)⌋₊:ℝ)
    have he := Real.exp_pos (θ*L)
    linarith
  refine ⟨hYpos,?_,?_⟩
  · intro p hp
    have hp' := hp
    simp only [roundedFullPrimes, primesInBlock, Finset.mem_filter, Finset.mem_Ioc] at hp'
    have hfloor : ⌊(roundedFullX L:ℝ)⌋₊ = roundedFullX L := by simp
    rw [hfloor] at hp'
    refine ⟨hp'.2,?_⟩
    have hNle : N L*N L ≤ roundedFullX L := by exact_mod_cast hNexp.trans hceil
    exact lt_of_le_of_lt hNle hp'.1.1
  · intro p hp a ha
    have hp' := hp
    simp only [roundedFullPrimes, primesInBlock, Finset.mem_filter, Finset.mem_Ioc] at hp'
    have hfloor : ⌊(roundedFullX L:ℝ)⌋₊ = roundedFullX L := by simp
    rw [hfloor] at hp'
    have hpint : (roundedFullX L:ℤ) < p := by exact_mod_cast hp'.1.1
    have hDreal : (D L:ℝ) ≤ (roundedFullX L:ℝ) := hD.1.trans (hLsq.trans hceil)
    have hDint : D L ≤ (roundedFullX L:ℤ) := by exact_mod_cast hDreal
    have ha' := (abs_le.mp (hD.2 a ha)).1
    omega

#print axioms rounded_full_block_source_properties
end PrimeShifts
