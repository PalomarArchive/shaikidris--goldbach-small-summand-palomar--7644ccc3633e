module
public import Goldbach.IntegerSingularSource
public import Goldbach.IntegerQuotientDeviation
public import EulerSingularTail
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The product of singular-series factors strictly above a cutoff. -/
noncomputable def integerSingularTailFactor (m : ℕ) (h : Fin m → ℤ) (K p : ℕ) : ℂ :=
  if p ≤ K then 1 else integerSingularPrimeFactor m h p

/-- Uniform bound for the sum of singular-tail deviations. Good primes
contribute O(1/K); exceptional primes are charged to the discriminant. -/
theorem integer_singular_tail_deviation_sum (m : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      (∀ i, h i ≠ 0) → 1 ≤ D → (∀ i, |h i| ≤ D) → 2 ≤ K →
      (∑' p : ℕ, ‖integerSingularTailFactor m h K p - 1‖) ≤
        C₁ / K + C₂ * ((((m+1)^2 : ℕ) * Real.log (2*(D:ℝ)) / K) / Real.log K) := by
  classical
  obtain ⟨C₁, hC₁, hgood⟩ := integer_goodPrime_quotient_uniform m
  obtain ⟨C₂, hC₂, hbad⟩ := integer_local_uniform_deviation m
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro h D K hshift hD hh hK
  let Good := fun p : ℕ => p.Prime ∧ K < p ∧ ¬ (p : ℤ) ∣ paperDiscriminant h
  let Bad := fun p : ℕ => p.Prime ∧ K < p ∧ (p : ℤ) ∣ paperDiscriminant h
  have hp_good (p : ℕ) (hp : Good p) :
      ‖integerSingularTailFactor m h K p - 1‖ ≤ C₁ / (p:ℝ)^2 := by
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.1.two_le
    have hg := hgood h p (fun _ => 0) hp.1 hshift hp.2.2 (by simp)
    simp only [integerSingularTailFactor, show ¬p ≤ K from not_le_of_gt hp.2.1, ↓reduceIte]
    simpa [integerSingularPrimeFactor, integerPrimorialQuotientFactor, hp.1] using hg
  have hp_bad (p : ℕ) (hp : Bad p) :
      ‖integerSingularTailFactor m h K p - 1‖ ≤ C₂ / (p:ℝ) := by
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.1.two_le
    have hb := hbad h p (fun _ => 0) hp2 (by simp)
    simp only [integerSingularTailFactor, show ¬p ≤ K from not_le_of_gt hp.2.1, ↓reduceIte]
    simpa [integerSingularPrimeFactor, integerPrimorialQuotientFactor, hp.1] using hb
  have hK0 : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro T
  let G := T.filter Good
  let B := T.filter Bad
  have hG (p : ℕ) (hp : p ∈ G) : K < p := (Finset.mem_filter.mp hp).2.2.1
  have hB (p : ℕ) (hp : p ∈ B) : p.Prime ∧ K < p := by
    exact ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.1⟩
  have hBtail (p : ℕ) (hp : p ∈ B) :
      p.Prime ∧ (p:ℤ) ∣ paperDiscriminant h ∧ (K:ℝ) ≤ p := by
    have hpb := (Finset.mem_filter.mp hp).2
    refine ⟨hpb.1, hpb.2.2, ?_⟩
    exact_mod_cast (le_of_lt hpb.2.1)
  have hsum : (∑ p ∈ T, ‖integerSingularTailFactor m h K p - 1‖) =
      (∑ p ∈ G, ‖integerSingularTailFactor m h K p - 1‖) +
        (∑ p ∈ B, ‖integerSingularTailFactor m h K p - 1‖) := by
    dsimp [G, B]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hpT
    by_cases hk : p ≤ K
    · simp [integerSingularTailFactor, hk, not_lt_of_ge hk]
    · by_cases hp : p.Prime
      · by_cases hd : (p:ℤ) ∣ paperDiscriminant h <;> simp [hp, hd, Nat.lt_of_not_ge hk]
      · simp [integerSingularTailFactor, hk, hp, integerSingularPrimeFactor, integerPrimorialQuotientFactor]
  rw [hsum]
  have hgsum : (∑ p ∈ G, ‖integerSingularTailFactor m h K p - 1‖) ≤ C₁/K := by
    calc
      _ ≤ ∑ p ∈ G, C₁ / (p:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro p hp
        exact hp_good p (Finset.mem_filter.mp hp).2
      _ = C₁ * ∑ p ∈ G, 1/(p:ℝ)^2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ C₁*(1/(K:ℝ)) := mul_le_mul_of_nonneg_left (finite_inverse_square_tail K (by omega) G hG) hC₁
      _ = _ := by ring
  have hbsum : (∑ p ∈ B, ‖integerSingularTailFactor m h K p - 1‖) ≤
      C₂ * ((((m+1)^2 : ℕ) * Real.log (2*(D:ℝ)) / K) / Real.log K) := by
    calc
      _ ≤ ∑ p ∈ B, C₂ / (p:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact hp_bad p (Finset.mem_filter.mp hp).2
      _ = C₂ * ∑ p ∈ B, 1/(p:ℝ) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ C₂ * ((∑ p ∈ B, Real.log p / p) / Real.log K) :=
        mul_le_mul_of_nonneg_left (high_prime_reciprocal_le_logarithmic K hK B hB) hC₂
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (paperDiscriminant_large_prime_tail m h D hD hh B K hK0 hBtail) hlogK.le) hC₂
  exact add_le_add hgsum hbsum

/-- The singular-series tail is uniformly within a reciprocal-logarithmic
error of one when log(2D) is at most a constant times the cutoff. -/
theorem integer_singular_tail_product_reciprocal_log (m : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      (∀ i, h i ≠ 0) → 1 ≤ D → (∀ i, |h i| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K →
      ‖(∏' p : ℕ, integerSingularTailFactor m h K p) - 1‖ ≤ C / Real.log K := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := integer_singular_tail_deviation_sum m
  let B : ℝ := C₁ + C₂ * (((m+1)^2 : ℕ) : ℝ) * A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B*Real.exp B, by positivity, ?_⟩
  intro h D K hshift hD hh hK hscale
  have hKpos : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlogK : 1 ≤ Real.log K := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    have he := Real.exp_one_lt_d9
    have hKreal : (3:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hlogpos : 0 < Real.log K := by linarith
  have hlogle : Real.log K ≤ (K:ℝ) := by
    have ht := Real.log_le_sub_one_of_pos hKpos
    linarith
  let f := integerSingularTailFactor m h K
  let S : ℝ := ∑' p : ℕ, ‖f p - 1‖
  have hsource : Summable (fun p => ‖integerSingularPrimeFactor m h p - 1‖) :=
    integerSingularPrimeFactor_summable_deviation m h hshift
  have hle (p : ℕ) : ‖f p - 1‖ ≤ ‖integerSingularPrimeFactor m h p - 1‖ := by
    by_cases hp : p ≤ K <;> simp [f, integerSingularTailFactor, hp]
  have hs : Summable (fun p => ‖f p - 1‖) := hsource.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hprod : Multipliable f := by
    have ht := multipliable_one_add_of_summable hs
    convert ht using 1
    funext p
    ring
  have hsum : S ≤ C₁/K + C₂ * ((((m+1)^2 : ℕ) * Real.log (2*(D:ℝ)) / K) / Real.log K) :=
    hbound h D K hshift hD hh (by omega)
  have hterm1 : C₁ / K ≤ C₁ / Real.log K :=
    div_le_div_of_nonneg_left hC₁ hlogpos hlogle
  have hterm2 : (((((m+1)^2 : ℕ) : ℝ) * Real.log (2*(D:ℝ)) / K) / Real.log K) ≤
      (((((m+1)^2 : ℕ) : ℝ) * A) / Real.log K) := by
    apply div_le_div_of_nonneg_right _ hlogpos.le
    apply (div_le_iff₀ hKpos).2
    nlinarith [mul_le_mul_of_nonneg_left hscale (show (0:ℝ) ≤ (((m+1)^2 : ℕ) : ℝ) by positivity)]
  have hSB : S ≤ B / Real.log K := by
    have ht := mul_le_mul_of_nonneg_left hterm2 hC₂
    calc
      _ ≤ C₁/K + C₂ * (((((m+1)^2 : ℕ) : ℝ) * Real.log (2*(D:ℝ)) / K) / Real.log K) := hsum
      _ ≤ C₁ / Real.log K + C₂ * (((((m+1)^2 : ℕ) : ℝ) * A) / Real.log K) := add_le_add hterm1 ht
      _ = _ := by dsimp [B]; ring
  have hS0 : 0 ≤ S := tsum_nonneg (fun _ => norm_nonneg _)
  have hSle : S ≤ B := by
    have hdiv : B / Real.log K ≤ B := by
      apply (div_le_iff₀ hlogpos).2
      nlinarith
    exact hSB.trans hdiv
  have hu : HasSum (fun p => ‖f p - (1:ℂ)‖) S := hs.hasSum
  have hv : HasSum (fun p => ‖f p - (1:ℂ)‖ + ‖(1:ℂ) - 1‖) S := by simpa using hs.hasSum
  have hp := norm_hasProd_sub_hasProd_le_exp f (fun _ => (1:ℂ)) (∏' p, f p) 1 S S
    hprod.hasProd hasProd_one hu hv
  calc
    _ ≤ S * Real.exp S := hp
    _ ≤ (B / Real.log K) * Real.exp B :=
      mul_le_mul hSB (Real.exp_le_exp.mpr hSle) (Real.exp_pos _).le (div_nonneg hB hlogpos.le)
    _ = _ := by ring


#print axioms integer_singular_tail_product_reciprocal_log
end GoldbachEvenClasses
