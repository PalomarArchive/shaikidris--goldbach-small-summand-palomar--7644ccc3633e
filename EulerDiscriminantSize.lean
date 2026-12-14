module
public import EulerZeroCardinality
public import EulerPrimeTail
@[expose] public section

namespace PrimeShifts
open Finset

/-- For shifts in [-D,D], the absolute-difference product is at most a
fixed power of 2D, independent of the offsets and of repeated shifts. -/
theorem paperDiscriminant_le_power (m : ℕ) (h : Fin m → ℤ) (D : ℤ)
    (hD : 1 ≤ D) (hh : ∀ i, |h i| ≤ D) :
    paperDiscriminant h ≤ (2 * D)^((m + 1)^2) := by
  classical
  let E := paperShiftSet h
  let P := (E.product E).filter (fun ab => ab.1 < ab.2)
  have hE (a : ℤ) (ha : a ∈ E) : |a| ≤ D := by
    change a ∈ insert 0 (Finset.univ.image h) at ha
    rcases Finset.mem_insert.mp ha with ha0 | haim
    · subst a; simpa using (show 0 ≤ D by linarith)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haim
      exact hh i
  have hcardE : E.card ≤ m + 1 := by
    calc
      _ ≤ (Finset.univ.image h).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin m)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = _ := by simp
  have hcardP : P.card ≤ (m + 1)^2 := by
    calc
      _ ≤ (E.product E).card := Finset.card_filter_le _ _
      _ = E.card * E.card := Finset.card_product _ _
      _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul hcardE hcardE
      _ = _ := by ring
  have hbase : (1 : ℤ) ≤ 2 * D := by linarith
  have hp : (∏ ab ∈ P, |ab.1 - ab.2|) ≤ (2 * D)^P.card := by
    calc
      _ ≤ ∏ _ab ∈ P, (2 * D) := by
        apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro ab hab
        have hm := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
        have htri := abs_sub ab.1 ab.2
        linarith [hE ab.1 hm.1, hE ab.2 hm.2]
      _ = _ := by simp
  change (∏ ab ∈ P, |ab.1 - ab.2|) ≤ _
  exact hp.trans (pow_le_pow_right₀ hbase hcardP)

/-- The logarithm of the manuscript discriminant grows at most linearly in
log(2D), with a coefficient depending only on the number of coordinates. -/
theorem paperDiscriminant_log_bound (m : ℕ) (h : Fin m → ℤ) (D : ℤ)
    (hD : 1 ≤ D) (hh : ∀ i, |h i| ≤ D) :
    Real.log (paperDiscriminant h : ℝ) ≤
      ((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) := by
  have hnonneg : 0 ≤ paperDiscriminant h := by
    unfold paperDiscriminant
    exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hpos : 0 < paperDiscriminant h :=
    lt_of_le_of_ne hnonneg (Ne.symm (paperDiscriminant_ne_zero h))
  have hposR : (0 : ℝ) < (paperDiscriminant h : ℝ) := by exact_mod_cast hpos
  have hbound : (paperDiscriminant h : ℝ) ≤ (2 * (D : ℝ))^((m + 1)^2) := by
    exact_mod_cast paperDiscriminant_le_power m h D hD hh
  have hlog := Real.log_le_log hposR hbound
  rw [Real.log_pow] at hlog
  exact hlog

/-- The large exceptional-prime tail is controlled by the shift radius
and the cutoff, uniformly over all nonzero shift patterns. -/
theorem paperDiscriminant_large_prime_tail (m : ℕ) (h : Fin m → ℤ) (D : ℤ)
    (hD : 1 ≤ D) (hh : ∀ i, |h i| ≤ D) (P : Finset ℕ) (B : ℝ) (hB : 0 < B)
    (hp : ∀ p ∈ P, p.Prime ∧ (p : ℤ) ∣ paperDiscriminant h ∧ B ≤ (p : ℝ)) :
    ∑ p ∈ P, Real.log (p : ℝ) / p ≤
      (((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ))) / B := by
  have hnonneg : 0 ≤ paperDiscriminant h := by
    unfold paperDiscriminant
    exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hN : 0 < (paperDiscriminant h).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (paperDiscriminant_ne_zero h))
  have ht := sum_log_prime_divisors_div_tail (paperDiscriminant h).natAbs hN P B hB
    (fun p hpP => ⟨(hp p hpP).1, Int.natCast_dvd.mp (hp p hpP).2.1, (hp p hpP).2.2⟩)
  have hcast : (((paperDiscriminant h).natAbs : ℕ) : ℝ) = (paperDiscriminant h : ℝ) := by
    have hi : ((paperDiscriminant h).natAbs : ℤ) = paperDiscriminant h := by
      rw [Int.natCast_natAbs, abs_of_nonneg hnonneg]
    have hc := congrArg (fun z : ℤ => (z : ℝ)) hi
    simpa only [Int.cast_natCast] using hc
  rw [hcast] at ht
  exact ht.trans (div_le_div_of_nonneg_right (paperDiscriminant_log_bound m h D hD hh) hB.le)

#print axioms paperDiscriminant_large_prime_tail
#print axioms paperDiscriminant_log_bound
#print axioms paperDiscriminant_le_power
end PrimeShifts
