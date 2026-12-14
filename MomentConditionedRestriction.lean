module
public import MomentConditionedFaces
public import MomentClassCRT
public import MomentSecondCombined
public import MomentUnionScale
@[expose] public section
namespace PrimeShifts
open Finset

/-- A shift good in a primorial residue class remains coprime to the
primorial for every integer in that class. -/
theorem shift_good_target_coprime (W b n : ℕ) (h : ℤ)
    (hclass : n % W = b) (hgood : shiftGoodInClass W b h) :
    (Int.natAbs ((n:ℤ)+h)).Coprime W := by
  have hunit : IsUnit (((b:ℤ)+h : ℤ) : ZMod W) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime]
    simpa [Nat.coprime_comm, shiftGoodInClass] using hgood
  have hcast : (n : ZMod W) = (b : ZMod W) := by
    have he := ZMod.natCast_mod n W
    rw [hclass] at he
    exact he.symm
  have hunit' : IsUnit (((n:ℤ)+h : ℤ) : ZMod W) := by
    simpa only [Int.cast_add, Int.cast_natCast, hcast] using hunit
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime] at hunit'
  simpa [Nat.coprime_comm] using hunit'

/-- For a good source class, every compatible divisor tuple is already
coprime to W, so the conditioned correlation may restrict to those tuples. -/
theorem conditioned_correlation_restrict_coprime {m : ℕ}
    (P : Finset ℕ) (T : Finset (Fin m → ℕ)) (h : Fin m → ℤ)
    (F : (Fin m → ℕ) → ℝ) (W b : ℕ)
    (hgood : ∀ i, shiftGoodInClass W b (h i)) :
    divisorCorrelation (P.filter (fun n => n % W = b)) T h F =
      divisorCorrelation (P.filter (fun n => n % W = b))
        (T.filter (fun d => ∀ i, (d i).Coprime W)) h F := by
  classical
  unfold divisorCorrelation
  apply Finset.sum_congr rfl
  intro n hn
  have hclass := (Finset.mem_filter.mp hn).2
  have hfilter : T.filter (fun d => correlationCompatible h d n) =
      (T.filter (fun d => ∀ i, (d i).Coprime W)).filter (fun d => correlationCompatible h d n) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd,hcompat⟩
      refine ⟨⟨hd,?_⟩,hcompat⟩
      intro i
      have htarget := shift_good_target_coprime W b n (h i) hclass (hgood i)
      exact htarget.coprime_dvd_left (Int.natCast_dvd.mp (hcompat i))
    · rintro ⟨⟨hd,_⟩,hcompat⟩
      exact ⟨hd,hcompat⟩
  rw [hfilter]

/-- The actual second moment on a good source class is exactly a sum of
primorial-coprime correlations, as required by the (A.9) estimate. -/
theorem conditioned_second_moment_eq_coprime_correlations {N M : ℕ}
    (P : Finset ℕ) (J : Finset ℤ) (w χ : ℝ → ℝ) (L ρ : ℝ) (W b : ℕ)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hgood : ∀ a ∈ J, shiftGoodInClass W b a)
    (hnz : ∀ n ∈ P.filter (fun n => n % W = b), ∀ a ∈ J, (n:ℤ)+a ≠ 0) :
    (∑ n ∈ P.filter (fun n => n % W = b),
      Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) =
      ∑ S ∈ J.powerset, ∑ T ∈ J.powerset,
        divisorCorrelation (P.filter (fun n => n % W = b))
          ((boundedCorrelationTuples (S.card+T.card) (N*N)).filter
            (fun d => ∀ i, (d i).Coprime W))
          (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
          (fun z => truncatedCumulativeSimplexTest M w χ L S.card
              (fun i => z (Fin.castAdd T.card i)) *
            truncatedCumulativeSimplexTest M w χ L T.card
              (fun i => z (Fin.natAdd S.card i))) := by
  classical
  rw [log_second_moment_eq_combined_correlations (P.filter (fun n => n % W = b))
    J w χ L ρ hL hN hχ hnz]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  apply conditioned_correlation_restrict_coprime
  intro i
  have hi : (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)) i ∈
      shiftValues (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)) := by
    simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i,rfl⟩
  rw [paired_shiftValues_eq_union S T rfl rfl] at hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hgood _ (Finset.mem_powerset.mp hS hi)
  · exact hgood _ (Finset.mem_powerset.mp hT hi)

#print axioms conditioned_correlation_restrict_coprime
#print axioms conditioned_second_moment_eq_coprime_correlations
end PrimeShifts
