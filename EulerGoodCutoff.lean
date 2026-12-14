module
public import EulerCutoffSums
@[expose] public section

namespace PrimeShifts
open Finset

/-- Sum the variation over any finite set of good primes. Splitting at K
combines the O(δ log(p)/p) bound with the O(p^-2) cancellation estimate. -/
theorem goodPrime_frequency_sum_cutoff (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (h : Fin m → ℤ) (s : Fin m → ℂ) (δ : ℝ) (K : ℕ) (P : Finset ℕ),
      0 ≤ δ → 1 ≤ K → (∀ i, h i ≠ 0) → (∀ i, 0 ≤ (s i).re) →
      (∀ i, ‖s i‖ ≤ δ) →
      (∀ p ∈ P, 2 ≤ (p : ℝ) ∧ ¬ (p : ℤ) ∣ paperDiscriminant h) →
      (∑ p ∈ P, ‖paperSourceFactor m h p s / paperComparisonFactor m h p s -
        paperSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0)‖) ≤
        A * δ * (Real.log K * (1 + Real.log K)) + B / K := by
  obtain ⟨A, hA, hfreq⟩ := paper_local_frequency_variation m
  obtain ⟨C, hC, hgood⟩ := paper_discriminant_goodPrime_local_bound m
  refine ⟨A, 2 * C, hA, by positivity, ?_⟩
  intro h s δ K P hδ hK hshift hs hnorm hp
  let F := fun p => ‖paperSourceFactor m h p s / paperComparisonFactor m h p s -
    paperSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0)‖
  let Lo := P.filter (fun p => p ≤ K)
  let Hi := P.filter (fun p => ¬p ≤ K)
  have hlo (p : ℕ) (hpP : p ∈ Lo) : 1 ≤ p ∧ p ≤ K := by
    have hh := Finset.mem_filter.mp hpP
    have hp2 := (hp p hh.1).1
    constructor
    · have hp2' : 2 ≤ p := by exact_mod_cast hp2
      omega
    · exact hh.2
  have hhi (p : ℕ) (hpP : p ∈ Hi) : K < p := by
    exact lt_of_not_ge (Finset.mem_filter.mp hpP).2
  have hlow : (∑ p ∈ Lo, F p) ≤ A * δ * (Real.log K * (1 + Real.log K)) := by
    calc
      _ ≤ ∑ p ∈ Lo, (A * δ) * (Real.log p / p) := by
        apply Finset.sum_le_sum
        intro p hpLo
        have hh := hfreq h p s δ (hp p (Finset.mem_filter.mp hpLo).1).1 hδ hs hnorm
        dsimp [F]
        convert hh using 1
        ring
      _ = (A * δ) * ∑ p ∈ Lo, Real.log p / p := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (finite_log_over_n_bound K hK Lo hlo) (by positivity)
  have hhighlocal (p : ℕ) (hpP : p ∈ Hi) : F p ≤ (2 * C) / (p : ℝ)^2 := by
    have hp' := hp p (Finset.mem_filter.mp hpP).1
    have h1 := hgood h p s hp'.1 hshift hp'.2 hs
    have h0 := hgood h p (fun _ => 0) hp'.1 hshift hp'.2 (by simp)
    change ‖paperSourceFactor m h p s / paperComparisonFactor m h p s - 1‖ ≤ _ at h1
    change ‖paperSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0) - 1‖ ≤ _ at h0
    have ht := norm_sub_le
      (paperSourceFactor m h p s / paperComparisonFactor m h p s - 1)
      (paperSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0) - 1)
    have hid : (paperSourceFactor m h p s / paperComparisonFactor m h p s - 1) -
        (paperSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0) - 1) =
        paperSourceFactor m h p s / paperComparisonFactor m h p s -
          paperSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0) := by ring
    rw [hid] at ht
    dsimp [F]
    calc
      _ ≤ ‖paperSourceFactor m h p s / paperComparisonFactor m h p s - 1‖ +
          ‖paperSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0) - 1‖ := ht
      _ ≤ C / (p : ℝ)^2 + C / (p : ℝ)^2 := by gcongr
      _ = _ := by ring
  have hhigh : (∑ p ∈ Hi, F p) ≤ (2 * C) / K := by
    calc
      _ ≤ ∑ p ∈ Hi, (2 * C) * (1 / (p : ℝ)^2) := by
        apply Finset.sum_le_sum
        intro p hpP
        convert hhighlocal p hpP using 1
        ring
      _ = (2 * C) * ∑ p ∈ Hi, (1 / (p : ℝ)^2) := by rw [Finset.mul_sum]
      _ ≤ (2 * C) * (1 / K) := mul_le_mul_of_nonneg_left
        (finite_inverse_square_tail K (by omega) Hi hhi) (by positivity)
      _ = _ := by ring
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ K) F
  change (∑ p ∈ Lo, F p) + (∑ p ∈ Hi, F p) = ∑ p ∈ P, F p at hsplit
  change (∑ p ∈ P, F p) ≤ _
  rw [← hsplit]
  exact add_le_add hlow hhigh

#print axioms goodPrime_frequency_sum_cutoff
end PrimeShifts
