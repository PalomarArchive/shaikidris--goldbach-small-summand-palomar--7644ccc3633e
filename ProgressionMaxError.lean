module
public import ProgressionPointwiseEnvelope
public import ProgressionWeightedSaving
@[expose] public section
namespace PrimeShifts
open Finset

/-- Maximum prime-progression discrepancy over reduced classes, with zero
included so the definition also covers an empty residue range. -/
noncomputable def maxReducedProgressionError (P : Finset ℕ) (Y : ℝ) (q : ℕ) : ℝ := by
  classical
  exact (insert 0 (Finset.range q)).sup' (by simp) fun a =>
    if a < q ∧ a.Coprime q then |logPrimeResidue P q a - Y/q.totient| else 0

theorem maxReducedProgressionError_nonneg (P : Finset ℕ) (Y : ℝ) (q : ℕ) :
    0 ≤ maxReducedProgressionError P Y q := by
  classical
  unfold maxReducedProgressionError
  have hh := Finset.le_sup' (f := fun a : ℕ =>
    if a < q ∧ a.Coprime q then |logPrimeResidue P q a - Y/q.totient| else 0)
    (Finset.mem_insert_self 0 (Finset.range q))
  split_ifs at hh
  · exact (abs_nonneg _).trans hh
  · exact hh

theorem reduced_progression_error_le_max (P : Finset ℕ) (Y : ℝ) (q a : ℕ)
    (ha : a < q) (hac : a.Coprime q) :
    |logPrimeResidue P q a - Y/q.totient| ≤ maxReducedProgressionError P Y q := by
  classical
  unfold maxReducedProgressionError
  have hmem : a ∈ insert 0 (Finset.range q) := by simp [ha]
  have hh := Finset.le_sup' (f := fun b : ℕ =>
    if b < q ∧ b.Coprime q then |logPrimeResidue P q b - Y/q.totient| else 0)
    hmem
  rw [if_pos ⟨ha,hac⟩] at hh
  exact hh

/-- The actual reduced-class maximum satisfies the elementary pointwise
C Y z²/q envelope uniformly over all q ≤ min(K,Y). -/
theorem maxReducedProgressionError_pointwise :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y K q : ℕ) (P : Finset ℕ) (z : ℝ),
      2 ≤ K → 1 ≤ Real.log K → 1 ≤ z → Real.log K ≤ z →
      Real.log (X+Y) ≤ z → 0 < q → q ≤ K → q ≤ Y →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y) →
      maxReducedProgressionError P Y q ≤ (C*(Y:ℝ)*z^2)/(q:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := prime_residue_error_pointwise
  refine ⟨C,hC,?_⟩
  intro X Y K q P z hK hlog hz hlogz htop hq hqK hqY hP
  classical
  unfold maxReducedProgressionError
  apply Finset.sup'_le
  intro a ha
  split_ifs with h
  · exact hbound X Y K q a P z hK hlog hz hlogz htop hq hqK hqY hP
  · positivity

/-- For the actual reduced-class maxima, an unweighted saving gives the
weighted correlation saving; the only analytic input is the stated sum bound. -/
theorem maxReducedProgressionError_weighted_saving (m : ℕ) :
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧ ∀ (X Y K : ℕ) (P : Finset ℕ) (z : ℝ) (k : ℕ),
      2 ≤ K → 1 ≤ Real.log K → 1 ≤ z → C ≤ z → Real.log K ≤ z →
      Real.log (X+Y) ≤ z → K ≤ Y →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y) →
      (∑ q ∈ squarefreeCorrelationModuli K, maxReducedProgressionError P Y q) ≤
        (Y:ℝ) / z^(2*k+3+⌈((2:ℝ)^m)^2⌉₊) →
      (∑ q ∈ squarefreeCorrelationModuli K,
        (((2^m)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y q) / Y ≤
        Real.sqrt Cd / z^k := by
  obtain ⟨C,hC,hpoint⟩ := maxReducedProgressionError_pointwise
  obtain ⟨Cd,hCd,hsaving⟩ := correlation_progression_error_saving m
  refine ⟨C,Cd,hC,hCd,?_⟩
  intro X Y K P z k hK hlog hz hCz hlogz htop hKY hP hsum
  have hY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hA : 0 ≤ C*(Y:ℝ)*z^2 := by positivity
  have hAbound : C*(Y:ℝ)*z^2 ≤ (Y:ℝ)*z^3 := by
    have hh := mul_le_mul_of_nonneg_right hCz (show 0 ≤ (Y:ℝ)*z^2 by positivity)
    nlinarith
  apply hsaving K (maxReducedProgressionError P Y) Y (C*(Y:ℝ)*z^2) z k 3
    hK hlog hY hz hlogz hA hAbound
  · intro q hq
    exact maxReducedProgressionError_nonneg P Y q
  · intro q hq
    have hi := (Finset.mem_filter.mp hq).1
    have hq := Finset.mem_Icc.mp hi
    exact hpoint X Y K q P z hK hlog hz hlogz htop hq.1 (hq.2) (hq.2.trans hKY) hP
  · exact hsum

#print axioms maxReducedProgressionError_weighted_saving

#print axioms maxReducedProgressionError_nonneg
#print axioms reduced_progression_error_le_max
#print axioms maxReducedProgressionError_pointwise
end PrimeShifts
