module
public import MomentConditionedMixedAssembly
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The conditioned marked moment assembles from the finite family of
actual off-diagonal and diagonal limits, with the exact binomial main term. -/
theorem conditioned_marked_moment_of_summed_limits
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ : ℝ)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (target : ℝ → ℤ → ℕ → ℕ)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
          (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
          target L a n ≠ 0)))
    (hoff : ∀ j ≤ M, ∀ k ≤ M, Tendsto (fun L : ℝ =>
      ∑ a ∈ J L, ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
        conditionedMarkedAllPair M (N L) w χ G L (Y L) (P L) (b L) a p) atTop (𝓝 0))
    (hdiag : ∀ j ≤ M, Tendsto (fun L : ℝ =>
      conditionedMarkedDiagonalTotal M j w χ G (J L) (N L) (P L) (Y L) L (b L)) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ Finset.range (M+1),
        (j+1:ℝ)*(((J L).card.choose (j+1):ℕ):ℝ)*
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
          markedSquareCoefficient M j w χ G) atTop (𝓝 0) := by
  classical
  have ho : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ a ∈ J L, ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
        conditionedMarkedAllPair M (N L) w χ G L (Y L) (P L) (b L) a p) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      tendsto_finsetSum (Finset.range (M+1)) (fun k hk =>
        hoff j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  have hd : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1),
      conditionedMarkedDiagonalTotal M j w χ G (J L) (N L) (P L) (Y L) L (b L)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      hdiag j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hsum := ho.add hd
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [hbase] with L ⟨hL,hN,hGsupport,hdata⟩
  have hmoment : (∑ a ∈ J L, (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
      Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) =
      ∑ a ∈ J L, ((∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
          conditionedMarkedAllPair M (N L) w χ G L (Y L) (P L) (b L) a p) +
      ∑ j ∈ Finset.range (M+1), ∑ S ∈ ((J L).erase a).powersetCard j,
        conditionedMarkedAllPair M (N L) w χ G L (Y L) (P L) (b L) a (S,S)) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hgood : ∀ h ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) h :=
      fun h hh => (hdata h hh).1
    exact conditioned_marked_square_split (P L) (J L) a (target L a) w χ G L (Y L) ρ (b L)
      ha hgood (hdata a ha).2.1 (hdata a ha).2.2 hGsupport hL hN hχ
  rw [hmoment]
  simp only [Finset.sum_add_distrib, conditionedMarkedDiagonalTotal, Finset.sum_sub_distrib]
  have hcomm : (∑ a ∈ J L, ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
        conditionedMarkedAllPair M (N L) w χ G L (Y L) (P L) (b L) a p) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1), ∑ a ∈ J L,
        ∑ p ∈ markedDimensionOffPairs ((J L).erase a) j k,
          conditionedMarkedAllPair M (N L) w χ G L (Y L) (P L) (b L) a p := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
  rw [hcomm, Finset.sum_comm (s := J L) (t := Finset.range (M+1))]
  ring

#print axioms conditioned_marked_moment_of_summed_limits
end PrimeShifts
