module
public import EulerExceptional
@[expose] public section

namespace PrimeShifts
open Finset

/-- The prime-source density factor is exponentially bounded regardless of
whether its allowed subsets coincide with the comparison subsets. -/
theorem primeSourceFamily_norm_exp {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (z : ι → ℂ) (q : ℝ) (hq : 2 ≤ q)
    (hz : ∀ U ∈ T, ‖∏ i ∈ U, z i‖ ≤ 1) :
    ‖primeSourceFamily T z q‖ ≤ Real.exp (2 * T.card / q) := by
  let A : ℂ := ∑ U ∈ T, (-1 : ℂ)^U.card * ∏ i ∈ U, z i
  have hA : ‖A‖ ≤ T.card := by
    calc
      _ ≤ ∑ U ∈ T, ‖(-1 : ℂ)^U.card * ∏ i ∈ U, z i‖ := norm_sum_le _ _
      _ ≤ ∑ _U ∈ T, (1 : ℝ) := by
        apply sum_le_sum
        intro U hU
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hz U hU
      _ = _ := by simp
  have hq0 : 0 < q := by linarith
  have hqm : 0 < q - 1 := by linarith
  have hden : ‖(q : ℂ) - 1‖ = q - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hqm]
  have hratio : 1 / (q - 1) ≤ 2 / q := by
    apply (div_le_div_iff₀ hqm hq0).2
    linarith
  have hc : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hdiv : ‖A / ((q : ℂ) - 1)‖ ≤ 2 * T.card / q := by
    rw [norm_div, hden]
    calc
      _ ≤ (T.card : ℝ) / (q - 1) := div_le_div_of_nonneg_right hA hqm.le
      _ = (T.card : ℝ) * (1 / (q - 1)) := by ring
      _ ≤ (T.card : ℝ) * (2 / q) := mul_le_mul_of_nonneg_left hratio hc
      _ = _ := by ring
  have hexp : 1 + 2 * T.card / q ≤ Real.exp (2 * T.card / q) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * T.card / q)
  change ‖1 + A / ((q : ℂ) - 1)‖ ≤ _
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖A / ((q : ℂ) - 1)‖ := norm_add_le _ _
    _ ≤ 1 + 2 * T.card / q := by simpa using add_le_add_left hdiv 1
    _ ≤ _ := hexp

/-- The reciprocal comparison factor has the required exponential bound,
including at primes removed by a small primorial. -/
theorem localComparison_inverse_norm_exp {ι : Type*} (O E : Finset ι)
    (z : ι → ℂ) (q : ℝ) (hq : 2 ≤ q)
    (hzO : ∀ i ∈ O, ‖z i‖ ≤ 1) (hzE : ∀ i ∈ E, ‖z i‖ ≤ 1) :
    ‖(localComparison O E z q)⁻¹‖ ≤ Real.exp ((O.card + E.card) * (2 / q)) := by
  have hO := (localProduct_and_inverse_exp O z q hq hzO).2
  have hE := (localProduct_and_inverse_exp E z q hq hzE).1
  simp only [localComparison, div_eq_mul_inv, mul_inv_rev, inv_inv, norm_mul]
  calc
    _ ≤ Real.exp (E.card * (2 / q)) * Real.exp (O.card * (2 / q)) :=
      mul_le_mul hE hO (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Exceptional-prime source/comparison bound. The source subset family T
may differ from the odd/even comparison families O and E. -/
theorem exceptional_quotient_norm_exp {ι : Type*} [DecidableEq ι]
    (T : Finset (Finset ι)) (O E : Finset (Finset ι))
    (z : ι → ℂ) (q : ℝ) (hq : 2 ≤ q)
    (hzT : ∀ U ∈ T, ‖∏ i ∈ U, z i‖ ≤ 1)
    (hzO : ∀ U ∈ O, ‖∏ i ∈ U, z i‖ ≤ 1)
    (hzE : ∀ U ∈ E, ‖∏ i ∈ U, z i‖ ≤ 1) :
    ‖primeSourceFamily T z q /
      localComparison O E (fun U => ∏ i ∈ U, z i) q‖ ≤
      Real.exp (2 * T.card / q + (O.card + E.card) * (2 / q)) := by
  rw [div_eq_mul_inv, norm_mul]
  calc
    _ ≤ Real.exp (2 * T.card / q) * Real.exp ((O.card + E.card) * (2 / q)) :=
      mul_le_mul (primeSourceFamily_norm_exp T z q hq hzT)
        (localComparison_inverse_norm_exp O E _ q hq hzO hzE)
        (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]

/-- A single explicit coordinate-count bound works even when the source and
comparison subset families are unrelated. -/
theorem exceptional_uniform_coordinate_bound (m : ℕ)
    (T O E : Finset (Finset (Fin m))) (s : Fin m → ℂ) (q : ℝ)
    (hq : 2 ≤ q) (hs : ∀ i, 0 ≤ (s i).re) :
    ‖primeSourceFamily T (fun i => (q : ℂ)^(-s i)) q /
      localComparison O E (fun U => ∏ i ∈ U, (q : ℂ)^(-s i)) q‖ ≤
      Real.exp (6 * (2 : ℝ)^m / q) := by
  have hpow (U : Finset (Fin m)) : ‖∏ i ∈ U, (q : ℂ)^(-s i)‖ ≤ 1 :=
    primePower_monomial_norm_le_one U s q (by linarith) (fun i _ => hs i)
  have hb := exceptional_quotient_norm_exp T O E (fun i => (q : ℂ)^(-s i)) q hq
    (fun U _ => hpow U) (fun U _ => hpow U) (fun U _ => hpow U)
  have hc (S : Finset (Finset (Fin m))) : (S.card : ℝ) ≤ (2 : ℝ)^m := by
    have hn : S.card ≤ 2^m := by
      simpa only [Fintype.card_finset, Fintype.card_fin] using S.card_le_univ
    exact_mod_cast hn
  apply hb.trans
  apply Real.exp_le_exp.mpr
  have hnum : 2 * (T.card : ℝ) + 2 * ((O.card : ℝ) + (E.card : ℝ)) ≤
      6 * (2 : ℝ)^m := by
    linarith [hc T, hc O, hc E]
  have hq0 : 0 ≤ q := by linarith
  have hd := div_le_div_of_nonneg_right hnum hq0
  convert hd using 1
  ring

/-- Uniform exceptional-prime estimate in the manuscript's factor notation. -/
theorem paper_exceptional_local_bound (m : ℕ) (h : Fin m → ℤ) (p : ℕ)
    (s : Fin m → ℂ) (hp : 2 ≤ (p : ℝ)) (hs : ∀ i, 0 ≤ (s i).re) :
    ‖(1 + (∑ U ∈ residueSubsetFamily h p,
        (-1 : ℂ)^U.card * ((p : ℝ) : ℂ)^(-(∑ i ∈ U, s i))) /
          (((p : ℝ) : ℂ) - 1)) /
        (∏ a ∈ shiftValues h, ∏ U ∈ shiftBlockFamily h a,
          (1 - ((p : ℝ) : ℂ)^(-(1 + ∑ i ∈ U, s i))) ^
            ((-1 : ℤ)^(U.card + 1)))‖ ≤ Real.exp (6 * (2 : ℝ)^m / p) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hb := exceptional_uniform_coordinate_bound m (residueSubsetFamily h p)
    ((shiftSubsetFamily h).filter (fun U => ¬Even U.card))
    ((shiftSubsetFamily h).filter (fun U => Even U.card)) s p hp hs
  rw [primeSourceFamily_as_sumPrimePowers _ _ _ hp0,
    localComparison_as_paper_product _ _ _ hp0] at hb
  exact hb

/-- The modified source factor is one at a prime in the small primorial;
its comparison quotient obeys the same uniform exponential bound. -/
theorem paper_primorial_local_bound (m : ℕ) (h : Fin m → ℤ) (p : ℕ)
    (s : Fin m → ℂ) (hp : 2 ≤ (p : ℝ)) (hs : ∀ i, 0 ≤ (s i).re) :
    ‖(1 : ℂ) /
        (∏ a ∈ shiftValues h, ∏ U ∈ shiftBlockFamily h a,
          (1 - ((p : ℝ) : ℂ)^(-(1 + ∑ i ∈ U, s i))) ^
            ((-1 : ℤ)^(U.card + 1)))‖ ≤ Real.exp (6 * (2 : ℝ)^m / p) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hb := exceptional_uniform_coordinate_bound m ∅
    ((shiftSubsetFamily h).filter (fun U => ¬Even U.card))
    ((shiftSubsetFamily h).filter (fun U => Even U.card)) s p hp hs
  rw [localComparison_as_paper_product _ _ _ hp0] at hb
  simpa [primeSourceFamily] using hb

#print axioms paper_exceptional_local_bound
#print axioms paper_primorial_local_bound
#print axioms exceptional_uniform_coordinate_bound
#print axioms localComparison_inverse_norm_exp
#print axioms exceptional_quotient_norm_exp
#print axioms primeSourceFamily_norm_exp
end PrimeShifts
