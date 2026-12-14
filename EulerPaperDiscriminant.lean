module
public import EulerPaperFactor
@[expose] public section

namespace PrimeShifts
open Finset

/-- Distinct shifts including the fixed origin. -/
noncomputable def paperShiftSet {ι : Type*} [Fintype ι] (h : ι → ℤ) : Finset ℤ :=
  insert 0 (Finset.univ.image h)

/-- The paper's product of absolute differences over ordered pairs e < e'. -/
noncomputable def paperDiscriminant {ι : Type*} [Fintype ι] (h : ι → ℤ) : ℤ :=
  ∏ ab ∈ ((paperShiftSet h).product (paperShiftSet h)).filter
    (fun ab => ab.1 < ab.2), |ab.1 - ab.2|

/-- Every difference between distinct members divides the paper's product. -/
theorem difference_dvd_paperDiscriminant {ι : Type*} [Fintype ι]
    (h : ι → ℤ) {a b : ℤ} (ha : a ∈ paperShiftSet h)
    (hb : b ∈ paperShiftSet h) (hne : a ≠ b) :
    a - b ∣ paperDiscriminant h := by
  classical
  by_cases hab : a < b
  · have hm : (a,b) ∈ ((paperShiftSet h).product (paperShiftSet h)).filter
        (fun ab => ab.1 < ab.2) := by simp [ha, hb, hab]
    exact dvd_trans (self_dvd_abs (a - b))
      (Finset.dvd_prod_of_mem (fun ab : ℤ × ℤ => |ab.1 - ab.2|) hm)
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm hne)
    have hm : (b,a) ∈ ((paperShiftSet h).product (paperShiftSet h)).filter
        (fun ab => ab.1 < ab.2) := by simp [ha, hb, hba]
    have hd : a - b ∣ |b - a| := by
      apply (dvd_abs _ _).mpr
      have hx : b - a = -(a - b) := by ring
      rw [hx]
      refine ⟨-1, ?_⟩
      ring
    exact dvd_trans hd
      (Finset.dvd_prod_of_mem (fun ab : ℤ × ℤ => |ab.1 - ab.2|) hm)

/-- For nonzero shifts, primes outside the manuscript discriminant have the
good-prime residue properties. -/
theorem paperDiscriminant_good {ι : Type*} [Fintype ι]
    (h : ι → ℤ) (p : ℕ) (hshift : ∀ i, h i ≠ 0)
    (hp : ¬ (p : ℤ) ∣ paperDiscriminant h) :
    (∀ i, h i % (p : ℤ) ≠ 0) ∧
    (∀ i j, h i % (p : ℤ) = h j % (p : ℤ) ↔ h i = h j) := by
  classical
  have hm (i : ι) : h i ∈ paperShiftSet h := by simp [paperShiftSet]
  have hz : (0 : ℤ) ∈ paperShiftSet h := by simp [paperShiftSet]
  constructor
  · intro i hi
    apply hp
    have hd : (p : ℤ) ∣ h i := Int.dvd_iff_emod_eq_zero.mpr hi
    have hpd := difference_dvd_paperDiscriminant h (hm i) hz (hshift i)
    simpa using dvd_trans hd (by simpa using hpd)
  · intro i j
    constructor
    · intro heq
      by_contra hne
      apply hp
      have hd : (p : ℤ) ∣ h i - h j := Int.dvd_iff_emod_eq_zero.mpr
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
      exact dvd_trans hd (difference_dvd_paperDiscriminant h (hm i) (hm j) hne)
    · intro heq
      rw [heq]

/-- The exact source and comparison factors satisfy the coordinate-uniform
quadratic bound outside the discriminant in the paper. -/
theorem paper_discriminant_goodPrime_local_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ),
      2 ≤ (p : ℝ) → (∀ i, h i ≠ 0) → ¬ (p : ℤ) ∣ paperDiscriminant h →
      (∀ i, 0 ≤ (s i).re) →
      ‖(1 + (∑ U ∈ residueSubsetFamily h p,
        (-1 : ℂ)^U.card * ((p : ℝ) : ℂ)^(-(∑ i ∈ U, s i))) /
          (((p : ℝ) : ℂ) - 1)) /
        (∏ a ∈ shiftValues h, ∏ U ∈ shiftBlockFamily h a,
          (1 - ((p : ℝ) : ℂ)^(-(1 + ∑ i ∈ U, s i))) ^
            ((-1 : ℤ)^(U.card + 1))) - 1‖ ≤ C / (p : ℝ)^2 := by
  obtain ⟨C, hC, hc⟩ := goodPrime_uniform_coordinate_bound m
  refine ⟨C, hC, ?_⟩
  intro h p s hp hshift hdisc hs
  obtain ⟨hnonzero, hseparate⟩ := paperDiscriminant_good h p hshift hdisc
  have hp0 : 0 < (p : ℝ) := by linarith
  have hbound := hc h p s hp hnonzero hseparate hs
  dsimp only at hbound
  rw [primeSourceFamily_as_sumPrimePowers _ _ _ hp0,
      localComparison_as_paper_product _ _ _ hp0] at hbound
  exact hbound

#print axioms paper_discriminant_goodPrime_local_bound
#print axioms difference_dvd_paperDiscriminant
#print axioms paperDiscriminant_good
end PrimeShifts
