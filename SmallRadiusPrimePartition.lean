module
public import SmallRadiusAverageMoment
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A source prime larger than the modulus belongs to a reduced class. -/
theorem prime_remainder_mem_reduced (W p : ℕ) (hW : 0 < W)
    (hp : p.Prime) (hWp : W < p) : p % W ∈ reducedShiftClasses W := by
  have hcop : p.Coprime W := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hW hWp)
  have hmod : (p % W).Coprime W := (ZMod.coprime_mod_iff_coprime p W).2 hcop
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW),hmod⟩

/-- A class-dependent weight sums over reduced residue classes exactly once
per source prime when every source prime exceeds the modulus. -/
theorem reduced_class_prime_partition (W : ℕ) (P : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (hW : 0 < W) (hP : ∀ p ∈ P, p.Prime ∧ W < p) :
    (∑ b ∈ reducedShiftClasses W, ∑ p ∈ P.filter (fun p => p % W = b), F p b) =
      ∑ p ∈ P, F p (p % W) := by
  classical
  have hmap : ∀ p ∈ P, p % W ∈ reducedShiftClasses W := by
    intro p hp
    exact prime_remainder_mem_reduced W p hW (hP p hp).1 (hP p hp).2
  have heq := Finset.sum_fiberwise_of_maps_to hmap (fun p => F p (p % W))
  rw [← heq]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro p hp
  have hm := (Finset.mem_filter.mp hp).2
  rw [hm]

/-- Eventually every prime in the rounded source block exceeds the
small-radius primorial. -/
theorem rounded_full_primes_exceed_primorial (θ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ p ∈ roundedFullPrimes θ L,
      p.Prime ∧ primorial (smallRadiusCutoff L) < p := by
  filter_upwards [small_radius_primorial_subexponential (1/2) (by norm_num),
    eventually_ge_atTop (0:ℝ)] with L hw hL
  intro p hp
  have hp' := hp
  simp only [roundedFullPrimes, primesInBlock, Finset.mem_filter, Finset.mem_Ioc] at hp'
  have hfloor : ⌊(roundedFullX L:ℝ)⌋₊ = roundedFullX L := by simp
  rw [hfloor] at hp'
  have hW : (primorial (smallRadiusCutoff L):ℝ) ≤ (roundedFullX L:ℝ) :=
    hw.trans ((Real.exp_le_exp.mpr (by linarith)).trans (Nat.le_ceil _))
  have hn : primorial (smallRadiusCutoff L) ≤ roundedFullX L := by exact_mod_cast hW
  exact ⟨hp'.2, lt_of_le_of_lt hn hp'.1.1⟩

/-- The normalized class sum is exactly one source-prime sum using each
prime's own residue class and corresponding filtered shift list. -/
theorem rounded_full_class_sum_eq_prime_sum (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ) (H : ℝ → Finset ℤ) :
    ∀ᶠ L : ℝ in atTop,
      let W := primorial (smallRadiusCutoff L)
      (∑ b ∈ reducedShiftClasses W,
        (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % W = b),
          Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass W b)))^2) /
            ((roundedFullY θ L:ℝ)/(Nat.totient W:ℝ))) / (Nat.totient W:ℝ) =
      (∑ n ∈ roundedFullPrimes θ L,
        Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass W (n%W))))^2) /
          (roundedFullY θ L:ℝ) := by
  filter_upwards [rounded_full_primes_exceed_primorial θ,
    rounded_exponential_source_conditions θ hθ hθ1] with L hp hs
  let W := primorial (smallRadiusCutoff L)
  have hW : 0 < W := primorial_pos _
  have hφ : (Nat.totient W:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Nat.totient_pos.mpr hW))
  have hY : (roundedFullY θ L:ℝ) ≠ 0 := by
    have hpos : 0 < (roundedFullY θ L:ℝ) := by
      change 0 < (⌊Real.exp (θ*L)⌋₊:ℝ)
      have he := Real.exp_pos (θ*L)
      linarith [hs.2.2.2]
    exact ne_of_gt hpos
  change (∑ b ∈ reducedShiftClasses W,
        (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % W = b),
          Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass W b)))^2) /
            ((roundedFullY θ L:ℝ)/(Nat.totient W:ℝ))) / (Nat.totient W:ℝ) = _
  rw [← Finset.sum_div]
  rw [reduced_class_prime_partition W (roundedFullPrimes θ L)
    (fun n b => Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass W b)))^2) hW hp]
  field_simp
  rfl

#print axioms rounded_full_class_sum_eq_prime_sum
#print axioms rounded_full_primes_exceed_primorial
#print axioms prime_remainder_mem_reduced
#print axioms reduced_class_prime_partition
end PrimeShifts
