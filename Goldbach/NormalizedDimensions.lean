module
public import Goldbach.IntegerConditionedLarger
public import Goldbach.IntegerDimensionBridge
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The actual normalized unweighted second moment on a good class is exactly
the finite sum of fixed-dimension integer correlation blocks. -/
theorem integer_conditioned_second_moment_by_dimension {N M : ℕ}
    (J : Finset ℤ) (w χ : ℝ → ℝ) (σ θ L ρ : ℝ) (b : ℕ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hNK : N*N ≤ ⌈Real.exp (σ*L)⌉₊)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hgood : ∀ a ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b a)
    (hnz : ∀ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % primorial (smallRadiusCutoff L) = b), ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % primorial (smallRadiusCutoff L) = b)
    (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^2) / (P.card:ℝ) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ S ∈ J.powerset.filter (fun S => S.card = j),
          ∑ T ∈ J.powerset.filter (fun T => T.card = k),
            integerFixedPairedCorrelation M j k w χ σ θ L b S T := by
  classical
  dsimp only
  rw [integer_second_moment_eq_larger_correlations _ J w χ L ρ hL hN hNK hχ hnz]
  simp_rw [Finset.sum_div]
  let f : Finset ℤ → Finset ℤ → ℝ := fun S T =>
    integerFixedPairedCorrelation M S.card T.card w χ σ θ L b S T
  have hraw : (∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
      integerDivisorCorrelation
        ((Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % primorial (smallRadiusCutoff L) = b))
        (boundedCorrelationTuples (S.card+T.card) ⌈Real.exp (σ*L)⌉₊)
        (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
        (fun z => truncatedCumulativeSimplexTest M w χ L S.card (fun i => z (Fin.castAdd T.card i)) *
          truncatedCumulativeSimplexTest M w χ L T.card (fun i => z (Fin.natAdd S.card i))) /
        (((Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % primorial (smallRadiusCutoff L) = b)).card:ℝ)) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, f S T := by
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro T hT
    have hh := integer_fixed_eq_source_class M S.card T.card w χ σ θ L b J S T
      (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) hgood
    simpa only [f, dite_eq_left rfl, dite_true] using hh.symm
  rw [hraw]
  let A := J.powerset.filter (fun S => S.card ≤ M)
  have hA : A ⊆ J.powerset := Finset.filter_subset _ _
  have hcard : ∀ S ∈ A, S.card ≤ M := fun S hS => (Finset.mem_filter.mp hS).2
  have hrestrict : (∑ S ∈ A, ∑ T ∈ A, f S T) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset, f S T := by
    calc
      _ = ∑ S ∈ A, ∑ T ∈ J.powerset, f S T := by
        apply Finset.sum_congr rfl
        intro S hS
        apply Finset.sum_subset hA
        intro T hT hnot
        have ht : M < T.card := by
          have : ¬ T.card ≤ M := by
            intro hh
            exact hnot (Finset.mem_filter.mpr ⟨hT,hh⟩)
          omega
        exact integer_fixed_above_cutoff M S.card T.card w χ σ θ L b S T (Or.inr ht)
      _ = _ := by
        apply Finset.sum_subset hA
        intro S hS hnot
        have hs : M < S.card := by
          have : ¬ S.card ≤ M := by
            intro hh
            exact hnot (Finset.mem_filter.mpr ⟨hS,hh⟩)
          omega
        apply Finset.sum_eq_zero
        intro T hT
        exact integer_fixed_above_cutoff M S.card T.card w χ σ θ L b S T (Or.inl hs)
  rw [← hrestrict, subset_pair_sum_by_dimension A M hcard f]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hkM : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hjfilter : A.filter (fun S => S.card = j) = J.powerset.filter (fun S => S.card = j) := by
    ext S
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS,_⟩,heq⟩
      exact ⟨hS,heq⟩
    · rintro ⟨hS,heq⟩
      exact ⟨⟨hS,by omega⟩,heq⟩
  have hkfilter : A.filter (fun S => S.card = k) = J.powerset.filter (fun S => S.card = k) := by
    ext S
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS,_⟩,heq⟩
      exact ⟨hS,heq⟩
    · rintro ⟨hS,heq⟩
      exact ⟨⟨hS,by omega⟩,heq⟩
  rw [hjfilter,hkfilter]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  have hs := (Finset.mem_filter.mp hS).2
  have ht := (Finset.mem_filter.mp hT).2
  subst j
  subst k
  rfl

#print axioms integer_conditioned_second_moment_by_dimension
end GoldbachEvenClasses
