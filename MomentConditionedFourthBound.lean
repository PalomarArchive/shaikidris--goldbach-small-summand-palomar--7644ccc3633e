module
public import MomentConditionedFourthEventual
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The conditioned fourth moment is uniformly bounded once the finitely
many fixed-dimensional weighted qW errors satisfy the displayed budget. -/
theorem conditioned_fourth_moment_eventual_bound
    (M : ℕ) (w χ : ℝ → ℝ) (ρ C₀ : ℝ) (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      0 < L → 1 ≤ D → (D:ℝ) ≤ L^2 → (∀ a ∈ J, a ≠ 0 ∧ |a| ≤ D) →
      Real.exp (ρ*L) ≤ N → Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4:ℕ):ℝ) → 0 < Y →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W → (∀ a ∈ J, shiftGoodInClass W b a) →
      (∀ n ∈ P.filter (fun n => n%W=b), ∀ a ∈ J, (n:ℤ)+a ≠ 0) →
      (J.card:ℝ)*(((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C₀ →
      (∀ j ≤ M, ∀ k ≤ M, ∀ l ≤ M, ∀ m ≤ M,
        (J.card:ℝ)^((j+k)+(l+m)) *
          conditionedMarkedProgressionError ((j+k)+(l+m)) (N^4) P Y L ≤ 1) →
      |(∑ n ∈ P.filter (fun n => n%W=b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4) /
          (Y/(Nat.totient W:ℝ))| ≤ H := by
  classical
  let I := Fin (M+1) × Fin (M+1) × Fin (M+1) × Fin (M+1)
  have heach : ∀ d : I, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ a ∈ J, a ≠ 0 ∧ |a| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W → (J.card:ℝ)*(((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C₀ →
      (J.card:ℝ)^(((d.1:ℕ)+(d.2.1:ℕ))+((d.2.2.1:ℕ)+(d.2.2.2:ℕ))) *
        conditionedMarkedProgressionError (((d.1:ℕ)+(d.2.1:ℕ))+((d.2.2.1:ℕ)+(d.2.2.2:ℕ))) N P Y L ≤ 1 →
      |∑ p ∈ fourDimensionFamily J d.1 d.2.1 d.2.2.1 d.2.2.2,
        conditionedFourDimensionCorrelation M d.1 d.2.1 d.2.2.1 d.2.2.2 w χ L N P (Y/(Nat.totient W:ℝ)) W b p| ≤ H := by
    intro d
    exact conditioned_four_dimension_eventual_bound M d.1 d.2.1 d.2.2.1 d.2.2.2 w χ ρ C₀ hρ hC₀ hw hwcompact hχ hcut
  choose H hH hbound using heach
  refine ⟨((M+1:ℕ):ℝ)^4 * ∑ d : I, H d, mul_nonneg (by positivity) (Finset.sum_nonneg (fun d _ => hH d)), ?_⟩
  have hevent : ∀ᶠ L : ℝ in atTop, ∀ d : I, _ := Filter.eventually_all.mpr hbound
  filter_upwards [hevent] with L hall
  intro J D N P Y b hL hD hDle hshift hN hN4 hY hP
  dsimp only
  intro hb hbc hgood hnz hsize hprog
  rw [conditioned_fourth_moment_by_dimension P J w χ L ρ (Y/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))
    (primorial (smallRadiusCutoff L)) b hL hN hcut hgood hnz]
  let G : ℕ → ℕ → ℕ → ℕ → ℝ := fun j k l m =>
    ∑ p ∈ fourDimensionFamily J j k l m,
      conditionedFourDimensionCorrelation M j k l m w χ L (N^4) P
        (Y/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) (primorial (smallRadiusCutoff L)) b p
  change |∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ l ∈ Finset.range (M+1), ∑ m ∈ Finset.range (M+1), G j k l m| ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ l ∈ Finset.range (M+1), ∑ m ∈ Finset.range (M+1), |G j k l m| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro j hj
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro k hk
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro l hl
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ l ∈ Finset.range (M+1), ∑ m ∈ Finset.range (M+1), ∑ d : I, H d := by
      apply Finset.sum_le_sum; intro j hj
      apply Finset.sum_le_sum; intro k hk
      apply Finset.sum_le_sum; intro l hl
      apply Finset.sum_le_sum; intro m hm
      let d : I := (⟨j,Finset.mem_range.mp hj⟩,⟨k,Finset.mem_range.mp hk⟩,
        ⟨l,Finset.mem_range.mp hl⟩,⟨m,Finset.mem_range.mp hm⟩)
      have hd := hall d J D (N^4) P Y b hD hDle hshift hN4 hY hP hb hbc hsize
        (hprog j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
          l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
      exact hd.trans (Finset.single_le_sum (fun x _ => hH x) (Finset.mem_univ d))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

#print axioms conditioned_fourth_moment_eventual_bound
end PrimeShifts
