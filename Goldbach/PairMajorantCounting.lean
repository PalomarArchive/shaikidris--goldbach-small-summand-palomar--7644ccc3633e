module
public import Goldbach.PairPositiveMajorant
@[expose] public section

/-!
# Counting Goldbach endpoints above a threshold using a positive majorant
-/

namespace Goldbach

open Finset

/-- The finite counting inequality underlying the small-threshold proportion
bound. The discarded normalized mass costs at most the scaled threshold
divided by the positive lower bound for `F`. -/
theorem normalizedSmallGoldbach_threshold_le_shiftedWeight
    (X Y c b t : ℝ) (h : ℕ) (ν F : ℕ → ℝ) (hX : 1 ≤ X) (hc : 0 < c)
    (hb : 0 < b) (ht : 0 ≤ t) (hh : 3 ≤ h) (hhX : (h : ℝ) ≤ X)
    (hν : ∀ q, 0 ≤ ν q)
    (hprime : ∀ q ∈ PrimeShifts.primesInBlock (X - h) (Y + h), c * Real.log X ≤ ν q)
    (hF : ∀ N ∈ evenBlock X Y, b ≤ F N) :
    let g := normalizedSmallGoldbachCount X h
    let U := meanShiftedWeight ν h
    let E := evenBlock X Y
    let hits := E.filter (fun N => t < (smallGoldbachCount h N : ℝ))
    let threshold := (Real.log X / ((oddPrimesUpTo h).card : ℝ)) * t
    c * ((∑ N ∈ E, g N / F N) - (E.card : ℝ) * (threshold / b)) ≤
      (hits.card : ℝ) + Real.sqrt ((E.card : ℝ) * ∑ N ∈ E, (U N - F N)^2) / b := by
  let g := normalizedSmallGoldbachCount X h
  let U := meanShiftedWeight ν h
  let E := evenBlock X Y
  let above := fun N => t < (smallGoldbachCount h N : ℝ)
  let hits := E.filter above
  let rest := E.filter (fun N => ¬ above N)
  let K : ℝ := (oddPrimesUpTo h).card
  let threshold := (Real.log X / K) * t
  change c * ((∑ N ∈ E, g N / F N) - (E.card : ℝ) * (threshold / b)) ≤
    (hits.card : ℝ) + Real.sqrt ((E.card : ℝ) * ∑ N ∈ E, (U N - F N)^2) / b
  have hscale : 0 ≤ Real.log X / K := div_nonneg (Real.log_nonneg hX) (Nat.cast_nonneg _)
  have ht' : 0 ≤ threshold := mul_nonneg hscale ht
  have hrest : (∑ N ∈ rest, g N / F N) ≤ (E.card : ℝ) * (threshold / b) := calc
    _ ≤ ∑ _N ∈ rest, threshold / b := by
      apply sum_le_sum
      intro N hN
      obtain ⟨hNE, hlow⟩ := mem_filter.mp hN
      have hnot : (smallGoldbachCount h N : ℝ) ≤ t := le_of_not_gt hlow
      have hFn := hF N hNE
      have hFpos := hb.trans_le hFn
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnot hscale) hFpos.le).trans
        (div_le_div_of_nonneg_left ht' hb hFn)
    _ ≤ ∑ _N ∈ E, threshold / b :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => div_nonneg ht' hb.le)
    _ = _ := by simp [nsmul_eq_mul]
  have hsplit : (∑ N ∈ hits, g N / F N) + (∑ N ∈ rest, g N / F N) =
      ∑ N ∈ E, g N / F N := sum_filter_add_sum_filter_not E above _
  have htrim : (∑ N ∈ E, g N / F N) - (E.card : ℝ) * (threshold / b) ≤
      ∑ N ∈ hits, g N / F N := by linarith
  have hmass : c * (∑ N ∈ hits, g N / F N) ≤
      ∑ N ∈ hits, (1 + |U N - F N| / b) := by
    rw [mul_sum]
    apply sum_le_sum
    intro N hN
    have hNE := (mem_filter.mp hN).1
    have hFn := hF N hNE
    have hFpos := hb.trans_le hFn
    calc
      _ = (c * g N) / F N := by ring
      _ ≤ U N / F N := div_le_div_of_nonneg_right
        (normalizedSmallGoldbachCount_le_shiftedWeight X Y c h ν hh hhX hν hprime N hNE)
        hFpos.le
      _ = 1 + (U N - F N) / F N := by
        field_simp [hFpos.ne']
        ring
      _ ≤ _ := add_le_add le_rfl
        ((div_le_div_of_nonneg_right (le_abs_self _) hFpos.le).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) hb hFn))
  have herror : (∑ N ∈ E, |U N - F N|) ≤
      Real.sqrt ((E.card : ℝ) * ∑ N ∈ E, (U N - F N)^2) := by
    have hcauchy := sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun N => |U N - F N|)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcauchy
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    have hnonneg : 0 ≤ (E.card : ℝ) * ∑ N ∈ E, (U N - F N)^2 :=
      mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))
    rwa [Real.sq_sqrt hnonneg]
  have herrorHits : (∑ N ∈ hits, |U N - F N|) ≤
      Real.sqrt ((E.card : ℝ) * ∑ N ∈ E, (U N - F N)^2) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun N _ _ => abs_nonneg (U N - F N))).trans
      herror
  calc
    _ ≤ c * (∑ N ∈ hits, g N / F N) := mul_le_mul_of_nonneg_left htrim hc.le
    _ ≤ ∑ N ∈ hits, (1 + |U N - F N| / b) := hmass
    _ = (hits.card : ℝ) + (∑ N ∈ hits, |U N - F N|) / b := by
      rw [sum_add_distrib, sum_div]
      simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right herrorHits hb.le)

end Goldbach
