module
public import Goldbach.Definitions
public import PrimeShifts.Definitions
@[expose] public section

/-!
# Positive weight transfer for logarithmic Goldbach cutoffs

A single nonnegative weight on the large summands bounds the normalized
representation count. The mixed moment retains one power of the majorant
coefficient.
-/

namespace Goldbach

open Finset

/-- The Goldbach count on the scale `K_h / log X`. -/
noncomputable def normalizedSmallGoldbachCount (X : ℝ) (h N : ℕ) : ℝ :=
  (Real.log X / ((oddPrimesUpTo h).card : ℝ)) * smallGoldbachCount h N

/-- The same large-summand weight averaged over all admissible small primes. -/
noncomputable def meanShiftedWeight (ν : ℕ → ℝ) (h N : ℕ) : ℝ :=
  (∑ p ∈ oddPrimesUpTo h, ν (N - p)) / ((oddPrimesUpTo h).card : ℝ)

/-- Every representation contributes at least `c * log X` to the shifted
weight sum when the weight majorizes the large primes in the enlarged block. -/
theorem normalizedSmallGoldbachCount_le_shiftedWeight
    (X Y c : ℝ) (h : ℕ) (ν : ℕ → ℝ) (hh : 3 ≤ h) (hhX : (h : ℝ) ≤ X)
    (hν : ∀ q, 0 ≤ ν q)
    (hprime : ∀ q ∈ PrimeShifts.primesInBlock (X - h) (Y + h), c * Real.log X ≤ ν q)
    (N : ℕ) (hN : N ∈ evenBlock X Y) :
    c * normalizedSmallGoldbachCount X h N ≤ meanShiftedWeight ν h N := by
  let P := oddPrimesUpTo h
  let reps := P.filter (fun p => p ≤ N ∧ (N - p).Prime)
  have hK : 0 < (P.card : ℝ) := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨3, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨le_rfl, hh⟩, Nat.prime_three⟩⟩)
  have hleft : ⌊X - (h : ℝ)⌋₊ + h = ⌊X⌋₊ := by
    rw [← Nat.floor_add_natCast (sub_nonneg.mpr hhX)]
    congr 1
    ring
  have hright : X - (h : ℝ) + (Y + (h : ℝ)) = X + Y := by ring
  have hNBlock := mem_Ioc.mp (mem_filter.mp hN).1
  have hsum : (smallGoldbachCount h N : ℝ) * (c * Real.log X) ≤
      ∑ p ∈ P, ν (N - p) := calc
    _ = ∑ _p ∈ reps, c * Real.log X := by
      simp only [sum_const, nsmul_eq_mul, reps, P, smallGoldbachCount]
    _ ≤ ∑ p ∈ reps, ν (N - p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpSmall, hpN, hpPrime⟩ := mem_filter.mp hp
      have hpCutoff := (mem_Icc.mp (mem_filter.mp hpSmall).1).2
      apply hprime
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, ?_⟩, hpPrime⟩
      rw [hright]
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hν (N - p))
  unfold normalizedSmallGoldbachCount meanShiftedWeight
  have hK' : 0 < ((oddPrimesUpTo h).card : ℝ) := hK
  apply (le_div_iff₀ hK').2
  calc
    _ = (smallGoldbachCount h N : ℝ) * (c * Real.log X) := by
      field_simp [ne_of_gt hK']
    _ ≤ _ := hsum

/-- Finite mixed-moment transfer with the manuscript's length normalization.
The defect is measured on the same even block as the actual count. -/
theorem normalizedSmallGoldbach_secondMoment_le_shiftedWeight
    (X Y c : ℝ) (h : ℕ) (ν F : ℕ → ℝ) (hX : 1 ≤ X) (hY : 0 < Y)
    (hh : 3 ≤ h) (hhX : (h : ℝ) ≤ X)
    (hν : ∀ q, 0 ≤ ν q)
    (hprime : ∀ q ∈ PrimeShifts.primesInBlock (X - h) (Y + h), c * Real.log X ≤ ν q) :
    let g := normalizedSmallGoldbachCount X h
    let U := meanShiftedWeight ν h
    c * blockL2Sq X Y g ≤
      (1 / Y) * (∑ N ∈ evenBlock X Y, g N * F N) +
        Real.sqrt (blockL2Sq X Y g) * Real.sqrt (blockL2Sq X Y (fun N => U N - F N)) := by
  let g := normalizedSmallGoldbachCount X h
  let U := meanShiftedWeight ν h
  let E := evenBlock X Y
  let D := fun N => U N - F N
  change c * blockL2Sq X Y g ≤ (1 / Y) * (∑ N ∈ E, g N * F N) +
    Real.sqrt (blockL2Sq X Y g) * Real.sqrt (blockL2Sq X Y D)
  have hg (N : ℕ) : 0 ≤ g N := by
    dsimp only [g, normalizedSmallGoldbachCount]
    exact mul_nonneg (div_nonneg (Real.log_nonneg hX) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hmajorant : c * (∑ N ∈ E, g N ^ 2) ≤ ∑ N ∈ E, g N * U N := by
    rw [mul_sum]
    apply sum_le_sum
    intro N hN
    calc
      _ = g N * (c * g N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (normalizedSmallGoldbachCount_le_shiftedWeight X Y c h ν hh hhX hν hprime N hN) (hg N)
  have hsplit : (∑ N ∈ E, g N * U N) = (∑ N ∈ E, g N * F N) + ∑ N ∈ E, g N * D N := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro N _
    dsimp only [D]
    ring
  have hsqG : 0 ≤ ∑ N ∈ E, g N ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hsqD : 0 ≤ ∑ N ∈ E, D N ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hcauchy := sum_mul_sq_le_sq_mul_sq E g D
  have herror : (∑ N ∈ E, g N * D N) ≤
      Real.sqrt (∑ N ∈ E, g N ^ 2) * Real.sqrt (∑ N ∈ E, D N ^ 2) := by
    rw [← Real.sqrt_mul hsqG]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rwa [Real.sq_sqrt (mul_nonneg hsqG hsqD)]
  have hinv : (0 : ℝ) ≤ 1 / Y := by positivity
  calc
    _ = (1 / Y) * (c * ∑ N ∈ E, g N ^ 2) := by unfold blockL2Sq; ring
    _ ≤ (1 / Y) * ∑ N ∈ E, g N * U N := mul_le_mul_of_nonneg_left hmajorant hinv
    _ = (1 / Y) * (∑ N ∈ E, g N * F N) + (1 / Y) * ∑ N ∈ E, g N * D N := by
      rw [hsplit, mul_add]
    _ ≤ (1 / Y) * (∑ N ∈ E, g N * F N) +
        (1 / Y) * (Real.sqrt (∑ N ∈ E, g N ^ 2) * Real.sqrt (∑ N ∈ E, D N ^ 2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left herror hinv)
    _ = _ := by
      unfold blockL2Sq
      rw [Real.sqrt_mul hinv, Real.sqrt_mul hinv]
      calc
        _ = (1 / Y) * (∑ N ∈ E, g N * F N) +
            (Real.sqrt (1 / Y) * Real.sqrt (1 / Y)) *
              (Real.sqrt (∑ N ∈ E, g N ^ 2) * Real.sqrt (∑ N ∈ E, D N ^ 2)) := by
          rw [Real.mul_self_sqrt hinv]
        _ = _ := by ring

end Goldbach
