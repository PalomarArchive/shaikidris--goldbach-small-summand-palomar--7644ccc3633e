module
public import Goldbach.FourDimensionBound
public import Goldbach.FourthConditionedDimension
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- A fixed four-block dimension has a uniform bound when the total
class-density parameter is bounded. -/
theorem integer_four_dimension_eventual_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ C₀ : ℝ) (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (b : ℕ),
      b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ a ∈ J, a ≠ 0 ∧ |a| ≤ D) →
      (J.card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ →
      |∑ p ∈ fourDimensionFamily J j k l m,
        integerFourBlock M j k l m w χ σ θ L b (fourDimensionShift j k l m p)| ≤ H := by
  obtain ⟨A,hA,hbound⟩ := integer_four_dimension_sum_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k l m w χ ρ hρ hw hwc hχ hcut hbudget
  refine ⟨A*∑ t ∈ Finset.range (((j+k)+(l+m))+1), (16*C₀)^t, ?_, ?_⟩
  · exact mul_nonneg hA (Finset.sum_nonneg (fun t ht => pow_nonneg (by positivity) _))
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro J D b hb hD hDexp hDpow hshift hsize
  have hd : 0 ≤ (((primorial (smallRadiusCutoff L):ℝ)/
      (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) := by positivity
  have hgeom : ∑ t ∈ Finset.range (((j+k)+(l+m))+1),
      (16*(J.card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L))^t ≤
      ∑ t ∈ Finset.range (((j+k)+(l+m))+1), (16*C₀)^t := by
    apply Finset.sum_le_sum
    intro t ht
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hh := hL J D b hb hD hDexp hDpow hshift
  exact hh.trans (mul_le_mul_of_nonneg_left hgeom hA)

/-- The actual normalized integer fourth moment is bounded uniformly on
all good classes with bounded class-density parameter. -/
theorem integer_fourth_moment_uniform_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ) (ρ C₀ : ℝ) (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N b : ℕ),
      0 < L → b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ a ∈ J, a ≠ 0 ∧ |a| ≤ D) →
      Real.exp (ρ*L) ≤ N → N^4 ≤ ⌈Real.exp (σ*L)⌉₊ →
      (∀ a ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b a) →
      (∀ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b), ∀ a ∈ J, (n:ℤ)+a ≠ 0) →
      (J.card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ →
      |(let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % primorial (smallRadiusCutoff L) = b)
        (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L J)^4) / (P.card:ℝ))| ≤ H := by
  classical
  let I := Fin (M+1) × Fin (M+1) × Fin (M+1) × Fin (M+1)
  have heach : ∀ d : I, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (b : ℕ),
      b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ a ∈ J, a ≠ 0 ∧ |a| ≤ D) →
      (J.card:ℝ)*(((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ →
      |∑ p ∈ fourDimensionFamily J d.1 d.2.1 d.2.2.1 d.2.2.2,
        integerFourBlock M d.1 d.2.1 d.2.2.1 d.2.2.2 w χ σ θ L b
          (fourDimensionShift d.1 d.2.1 d.2.2.1 d.2.2.2 p)| ≤ H := by
    intro d
    exact integer_four_dimension_eventual_bound σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
      M d.1 d.2.1 d.2.2.1 d.2.2.2 w χ ρ C₀ hρ hC₀ hw hwc hχ hcut hbudget
  choose H hH hbound using heach
  refine ⟨((M+1:ℕ):ℝ)^4 * ∑ d : I, H d, mul_nonneg (by positivity) (Finset.sum_nonneg (fun d _ => hH d)), ?_⟩
  have hevent : ∀ᶠ L : ℝ in atTop, ∀ d : I, _ := Filter.eventually_all.mpr hbound
  filter_upwards [hevent] with L hall
  intro J D N b hL hb hD hDexp hDpow hshift hN hNK hgood hnz hsize
  dsimp only
  rw [integer_conditioned_fourth_moment_by_dimension
    (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)) J w χ L ρ
    (((Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % primorial (smallRadiusCutoff L) = b)).card:ℝ)
    (primorial (smallRadiusCutoff L)) b hL hN hNK hcut hgood hnz]
  let G : ℕ → ℕ → ℕ → ℕ → ℝ := fun j k l m =>
    ∑ p ∈ fourDimensionFamily J j k l m,
      integerFourBlock M j k l m w χ σ θ L b (fourDimensionShift j k l m p)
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
      have hd := hall d J D b hb hD hDexp hDpow hshift hsize
      exact hd.trans (Finset.single_le_sum (fun x _ => hH x) (Finset.mem_univ d))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

#print axioms integer_four_dimension_eventual_bound
#print axioms integer_fourth_moment_uniform_bound
end GoldbachEvenClasses
