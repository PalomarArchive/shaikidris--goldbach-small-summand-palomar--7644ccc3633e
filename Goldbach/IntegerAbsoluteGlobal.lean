module
public import Goldbach.IntegerAbsoluteLocal
public import Mathlib.Analysis.Normed.Group.Tannery
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- One Fourier-weighted term of the actual divisor-density expansion. -/
noncomputable def integerDivisorFourierTerm {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (d : Fin m → ℕ) : ℂ :=
  (∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) * ((d i : ℂ)^(-s i))) *
    (integerTupleDensity h d : ℂ)

/-- The sum of absolute divisor-density terms over a finite prime-support
set is exactly the product of the absolute local sums. -/
theorem integerFiniteDivisorAbsoluteSum_eq_product {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ) :
    (∑ d ∈ primeSupportedTuples (m := m) P, ‖integerDivisorFourierTerm h s d‖) =
      ∏ p : {p // p ∈ P}, integerLocalAbsoluteSum h p.1 s := by
  classical
  let weight := fun (p : {p // p ∈ P}) (B : Finset (Fin m)) =>
    (-1 : ℂ)^B.card * ((p.1:ℝ):ℂ)^(-(∑ i ∈ B, s i))
  let density := fun (p : {p // p ∈ P}) (B : Finset (Fin m)) =>
    (integerTupleDensity h (primeDivisorTuple p.1 B) : ℂ)
  have hlocal (p : {p // p ∈ P}) : integerLocalAbsoluteSum h p.1 s =
      ∑ B : Finset (Fin m), ‖weight p B * density p B‖ := by
    simp [integerLocalAbsoluteSum, weight, density]
  simp_rw [hlocal]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  unfold primeSupportedTuples
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro choice _
    rw [← Complex.norm_prod]
    congr 1
    unfold integerDivisorFourierTerm
    conv_rhs => rw [Finset.prod_mul_distrib]
    congr 1
    · let ext := extendPrimeChoice P choice
      have hsort : (∏ p : {p // p ∈ P}, weight p (choice p)) =
          ∏ p ∈ P, ((-1 : ℂ)^(ext p).card * ((p:ℝ):ℂ)^(-(∑ i ∈ ext p, s i))) := by
        rw [← Finset.prod_coe_sort P (fun p : ℕ =>
          (-1 : ℂ)^(ext p).card * ((p:ℝ):ℂ)^(-(∑ i ∈ ext p, s i)))]
        apply Finset.prod_congr rfl
        intro p hp
        simp [weight, ext, extendPrimeChoice, p.2]
      rw [hsort]
      exact (primeChoiceTuple_weight P hP ext s).symm
    · have hd := integerTupleDensity_primeChoiceTuple h P (extendPrimeChoice P choice) hP
      rw [hd]
      push_cast
      rw [← Finset.prod_attach P]
      apply Finset.prod_congr rfl
      intro p hp
      simp [density, extendPrimeChoice, p.2]
  · intro a ha b hb heq
    exact primeChoiceTuple_injective P hP heq

/-- The full divisor-density expansion is absolutely summable whenever the
real parts of all Fourier exponents are uniformly positive. -/
theorem integerDivisorFourierTerm_summable_norm {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 < σ)
    (hs : ∀ i, σ ≤ (s i).re) :
    Summable (fun d : Fin m → ℕ => ‖integerDivisorFourierTerm h s d‖) := by
  classical
  let C : ℝ := Real.exp ((2:ℝ)^(m+1) * ∑' n : ℕ, 1 / (n:ℝ)^(1+σ))
  apply summable_of_sum_le (fun _ => norm_nonneg _) (c := C)
  intro T
  let P : Finset ℕ := T.biUnion (fun d => Finset.univ.biUnion (fun i => (d i).primeFactors))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨d, hdT, hpd⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpd
    exact (Nat.mem_primeFactors.mp hpi).1
  let T' := T.filter (fun d => ∀ i, Squarefree (d i))
  have hsub : T' ⊆ primeSupportedTuples (m := m) P := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    apply (mem_primeSupportedTuples_iff P hP d).mpr
    intro i
    refine ⟨hd'.2 i, ?_⟩
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨d, hd'.1,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩⟩
  have hzero (d : Fin m → ℕ) (hd : ¬ ∀ i, Squarefree (d i)) :
      integerDivisorFourierTerm h s d = 0 := by
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    unfold integerDivisorFourierTerm
    have hz : (∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
        ((d i : ℂ)^(-s i))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hi]
      simp
    rw [hz, zero_mul]
  have hsum : (∑ d ∈ T, ‖integerDivisorFourierTerm h s d‖) =
      ∑ d ∈ T', ‖integerDivisorFourierTerm h s d‖ := by
    dsimp [T']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hd' : ∀ i, Squarefree (d i)
    · simp [hd']
    · simp [hd', hzero d hd']
  rw [hsum]
  calc
    _ ≤ ∑ d ∈ primeSupportedTuples (m := m) P, ‖integerDivisorFourierTerm h s d‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = ∏ p : {p // p ∈ P}, integerLocalAbsoluteSum h p.1 s :=
      integerFiniteDivisorAbsoluteSum_eq_product h P hP s
    _ = ∏ p ∈ P, integerLocalAbsoluteSum h p s :=
      Finset.prod_coe_sort P (fun p : ℕ => integerLocalAbsoluteSum h p s)
    _ ≤ C := integerLocalAbsoluteProduct_bound h P hP s σ hσ hs

/-- A nonsquarefree coordinate makes the divisor Fourier term vanish. -/
theorem integerDivisorFourierTerm_eq_zero_of_not_squarefree {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (d : Fin m → ℕ) (hd : ¬ ∀ i, Squarefree (d i)) :
    integerDivisorFourierTerm h s d = 0 := by
  classical
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  unfold integerDivisorFourierTerm
  have hz : (∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
      ((d i : ℂ)^(-s i))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hi]
    simp
  rw [hz, zero_mul]


#print axioms integerDivisorFourierTerm_summable_norm
end GoldbachEvenClasses
