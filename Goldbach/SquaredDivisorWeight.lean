module
public import Goldbach.ShiftedDivisorRounding
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
@[expose] public section

/-! # The squared divisor weight on prescribed intervals -/

namespace Goldbach

open Finset

/-- Group the squared divisor sum by the least common multiple of its two divisors. -/
noncomputable def squaredDivisorCoeff (D : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ ij ∈ ((Icc 1 D ×ˢ Icc 1 D).filter fun ij => ij.1.lcm ij.2 = m), a ij.1 * a ij.2

private theorem lcm_mem_squaredDivisorSupport (D : ℕ) (ij : ℕ × ℕ)
    (hij : ij ∈ Icc 1 D ×ˢ Icc 1 D) : ij.1.lcm ij.2 ∈ Icc 1 (D^2) := by
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  obtain ⟨hi₁, hiD⟩ := mem_Icc.mp hi
  obtain ⟨hj₁, hjD⟩ := mem_Icc.mp hj
  have hpos := Nat.lcm_pos (zero_lt_one.trans_le hi₁) (zero_lt_one.trans_le hj₁)
  have hle := Nat.le_of_dvd (Nat.mul_pos (zero_lt_one.trans_le hi₁) (zero_lt_one.trans_le hj₁))
    (Nat.lcm_dvd_mul ij.1 ij.2)
  exact mem_Icc.mpr ⟨by omega, hle.trans (by simpa [pow_two] using Nat.mul_le_mul hiD hjD)⟩

theorem roughDivisorSum_squaredDivisorCoeff (D : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    roughDivisorSum (D^2) (squaredDivisorCoeff D a) n = (roughDivisorSum D a n)^2 := by
  let P := Icc 1 D ×ˢ Icc 1 D
  let f (ij : ℕ × ℕ) := if ij.1.lcm ij.2 ∣ n then a ij.1 * a ij.2 else 0
  calc
    _ = ∑ m ∈ Icc 1 (D^2), ∑ ij ∈ P.filter (fun ij => ij.1.lcm ij.2 = m), f ij := by
      unfold roughDivisorSum squaredDivisorCoeff
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : m ∣ n
      · rw [ite_eq_left hm]
        refine sum_congr rfl fun ij hij => ?_
        have he := (mem_filter.mp hij).2
        simp [f, he, hm]
      · rw [ite_eq_right hm]
        exact (sum_eq_zero fun ij hij => by simp [f, (mem_filter.mp hij).2, hm]).symm
    _ = ∑ ij ∈ P, f ij := sum_fiberwise_of_maps_to (lcm_mem_squaredDivisorSupport D) f
    _ = _ := by
      rw [show P = Icc 1 D ×ˢ Icc 1 D from rfl, sum_product]
      unfold roughDivisorSum
      simp only [pow_two, sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hi : i ∣ n <;> by_cases hj : j ∣ n <;> simp [f, Nat.lcm_dvd_iff, hi, hj, mul_comm]

theorem squaredDivisorCoeff_abs_mass (D : ℕ) (a : ℕ → ℝ) :
    ∑ m ∈ Icc 1 (D^2), |squaredDivisorCoeff D a m| ≤ (∑ d ∈ Icc 1 D, |a d|)^2 := by
  let P := Icc 1 D ×ˢ Icc 1 D
  let f (ij : ℕ × ℕ) := |a ij.1 * a ij.2|
  calc
    _ ≤ ∑ m ∈ Icc 1 (D^2), ∑ ij ∈ P.filter (fun ij => ij.1.lcm ij.2 = m), f ij := by
      exact sum_le_sum fun m _ => abs_sum_le_sum_abs _ _
    _ = ∑ ij ∈ P, f ij := sum_fiberwise_of_maps_to (lcm_mem_squaredDivisorSupport D) f
    _ = _ := by
      rw [show P = Icc 1 D ×ˢ Icc 1 D from rfl, sum_product, pow_two, sum_mul]
      simp [f, abs_mul, mul_sum]

/-- The manuscript uses `S = log R / cχ` and `D = floor R`. -/
noncomputable def squaredDivisorWeight (S : ℝ) (D : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  S * (roughDivisorSum D a n)^2

theorem squaredDivisorWeight_nonneg {S : ℝ} (hS : 0 ≤ S) (D : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    0 ≤ squaredDivisorWeight S D a n := mul_nonneg hS (sq_nonneg _)

theorem squaredDivisorWeight_at_prime {D q : ℕ} (hD : 1 ≤ D) (hq : q.Prime) (hDq : D < q)
    (S : ℝ) (a : ℕ → ℝ) (ha : a 1 = 1) : squaredDivisorWeight S D a q = S := by
  unfold squaredDivisorWeight roughDivisorSum
  have hs : (∑ d ∈ Icc 1 D, if d ∣ q then a d else 0) = 1 := by
    rw [sum_eq_single 1]
    · simp [ha]
    · intro d hd hd₁
      have hdq : ¬ d ∣ q := by
        intro h
        rcases (Nat.dvd_prime hq).mp h with he | he
        · exact hd₁ he
        · exact (not_lt_of_ge (mem_Icc.mp hd).2) (by simpa [he] using hDq)
      simp [hdq]
    · exact fun h => (h (mem_Icc.mpr ⟨le_rfl, hD⟩)).elim
  simp [hs]

/-- Expanding the two squares costs the fourth power of the absolute
coefficient mass, uniformly in the real start and the shift. -/
theorem squaredDivisorWeight_interval_pair_complete_bound {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 < Y)
    (S : ℝ) (D k : ℕ) (a : ℕ → ℝ) :
    let Q := (D^2).factorial
    |(∑ n ∈ Ioc ⌊x⌋₊ ⌊x+Y⌋₊, squaredDivisorWeight S D a n * squaredDivisorWeight S D a (n+k)) / Y -
      (∑ n ∈ range Q, squaredDivisorWeight S D a n * squaredDivisorWeight S D a (n+k)) / (Q:ℝ)| ≤
      S^2 * (∑ d ∈ Icc 1 D, |a d|)^4 / Y := by
  intro Q
  let c := squaredDivisorCoeff D a
  have hQ : 0 < Q := Nat.factorial_pos _
  have hper (d : ℕ) (hd : d ∈ Icc 1 (D^2)) (_ : c d ≠ 0) : d ∣ Q :=
    Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  unfold squaredDivisorWeight
  simp_rw [← roughDivisorSum_squaredDivisorCoeff D a]
  rw [normalized_roughDivisorSum_interval_pair_residual hY (D^2) Q k c hQ hper,
    abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg S) hY.le)]
  have hmass := squaredDivisorCoeff_abs_mass D a
  calc
    _ ≤ (S^2 / Y) * (∑ m ∈ Icc 1 (D^2), |c m|)^2 :=
      mul_le_mul_of_nonneg_left (roughPairIntervalResidual_abs_le hx hY.le (D^2) k c) (by positivity)
    _ ≤ (S^2 / Y) * ((∑ d ∈ Icc 1 D, |a d|)^2)^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hmass 2) (by positivity)
    _ = _ := by ring

/-- The Möbius coefficient at the smooth logarithmic cutoff of Appendix C. -/
noncomputable def logarithmicDivisorCoeff (χ : ℝ → ℝ) (R : ℝ) (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * χ (Real.log (d : ℝ) / Real.log R)

theorem logarithmicDivisorCoeff_abs_le (χ : ℝ → ℝ) (R B : ℝ)
    (hχ : ∀ t, |χ t| ≤ B) (d : ℕ) : |logarithmicDivisorCoeff χ R d| ≤ B := by
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  rw [logarithmicDivisorCoeff, abs_mul]
  exact (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans (by simp [hχ])

theorem logarithmicDivisorCoeff_eq_zero_of_cutoff (χ : ℝ → ℝ) {R : ℝ} (hR : 1 < R)
    (hχ : ∀ t, 1 < t → χ t = 0) {d : ℕ} (hd : ⌊R⌋₊ < d) :
    logarithmicDivisorCoeff χ R d = 0 := by
  have hfloor : (⌊R⌋₊ : ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hRd : R < (d : ℝ) := (Nat.lt_floor_add_one R).trans_le hfloor
  have ht : 1 < Real.log (d : ℝ) / Real.log R :=
    (lt_div_iff₀ (Real.log_pos hR)).mpr (by simpa using Real.log_lt_log (by linarith) hRd)
  simp [logarithmicDivisorCoeff, hχ _ ht]

/-- The positive weight uses the actual cutoff `R = X^σ` and normalization `log R / cχ`. -/
noncomputable def logarithmicSquaredDivisorWeight (χ : ℝ → ℝ) (cχ σ X : ℝ) (n : ℕ) : ℝ :=
  let R := X^σ
  squaredDivisorWeight (Real.log R / cχ) ⌊R⌋₊ (logarithmicDivisorCoeff χ R) n

theorem logarithmicSquaredDivisorWeight_nonneg (χ : ℝ → ℝ) {cχ σ X : ℝ}
    (hcχ : 0 < cχ) (hσ : 0 ≤ σ) (hX : 1 ≤ X) (n : ℕ) :
    0 ≤ logarithmicSquaredDivisorWeight χ cχ σ X n :=
  squaredDivisorWeight_nonneg
    (div_nonneg (Real.log_nonneg (Real.one_le_rpow hX hσ)) hcχ.le) _ _ n

theorem logarithmicSquaredDivisorWeight_at_prime (χ : ℝ → ℝ) {cχ σ X : ℝ}
    (hχ : χ 0 = 1) (hσ : 0 ≤ σ) (hX : 1 ≤ X) {q : ℕ} (hq : q.Prime) (hRq : X^σ < q) :
    logarithmicSquaredDivisorWeight χ cχ σ X q = (σ / cχ) * Real.log X := by
  have hD : 1 ≤ ⌊X^σ⌋₊ := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hX hσ)
  have hdq : ⌊X^σ⌋₊ < q := by exact_mod_cast
    (Nat.floor_le (Real.rpow_nonneg (by linarith) σ)).trans_lt hRq
  have ha : logarithmicDivisorCoeff χ (X^σ) 1 = 1 := by simp [logarithmicDivisorCoeff, hχ]
  unfold logarithmicSquaredDivisorWeight
  rw [squaredDivisorWeight_at_prime hD hq hdq _ _ ha,
    Real.log_rpow (by linarith : 0 < X)]
  ring

end Goldbach
