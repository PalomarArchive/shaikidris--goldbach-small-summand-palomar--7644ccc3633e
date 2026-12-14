module
public import Goldbach.NormalizedDimensions
public import Goldbach.DimensionSplit
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- The actual unweighted conditioned second moment has the diagonal main
term when all fixed-dimension diagonal and off-diagonal errors vanish. -/
theorem integer_second_moment_of_block_limits
    (M : ℕ) (w χ : ℝ → ℝ) (σ θ ρ : ℝ)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (b : ℝ → ℕ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧ (N L)*(N L) ≤ ⌈Real.exp (σ*L)⌉₊ ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L), ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdiag : ∀ j ≤ M, Tendsto (fun L : ℝ =>
      integerDiagBlock M j w χ (J L) σ θ L (b L) -
        integerClassMain M j w χ (J L) L) atTop (𝓝 0))
    (hoff : ∀ j ≤ M, ∀ k ≤ M, Tendsto (fun L : ℝ =>
      integerOffBlock M j k w χ (J L) σ θ L (b L)) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L)
      (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L (J L))^2) / (P.card:ℝ) -
        ∑ j ∈ Finset.range (M+1), integerClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  classical
  have hdiagSum : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1),
      (integerDiagBlock M j w χ (J L) σ θ L (b L) -
        integerClassMain M j w χ (J L) L)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      hdiag j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hoffSum : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1),
      ∑ k ∈ Finset.range (M+1), integerOffBlock M j k w χ (J L) σ θ L (b L))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      tendsto_finsetSum (Finset.range (M+1)) (fun k hk =>
        hoff j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
          k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
  have htotal := hoffSum.add hdiagSum
  simp only [zero_add] at htotal
  apply htotal.congr'
  filter_upwards [hbase] with L ⟨hL,hN,hNK,hgood,hnz⟩
  have hmoment := integer_conditioned_second_moment_by_dimension (N := N L) (M := M)
    (J L) w χ σ θ L ρ (b L) hL hN hNK hcut hgood hnz
  dsimp only at hmoment ⊢
  rw [hmoment]
  simp_rw [integer_dimension_block_split]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum (j : ℕ) (hj : j ∈ Finset.range (M+1)) :
      (∑ k ∈ Finset.range (M+1), if j = k then
        integerDiagBlock M j w χ (J L) σ θ L (b L) else 0) =
        integerDiagBlock M j w χ (J L) σ θ L (b L) := by
    simp [hj]
  have hsumall : (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      if j = k then integerDiagBlock M j w χ (J L) σ θ L (b L) else 0) =
      ∑ j ∈ Finset.range (M+1), integerDiagBlock M j w χ (J L) σ θ L (b L) := by
    apply Finset.sum_congr rfl
    exact hsum
  rw [hsumall]
  ring

#print axioms integer_second_moment_of_block_limits
end GoldbachEvenClasses
