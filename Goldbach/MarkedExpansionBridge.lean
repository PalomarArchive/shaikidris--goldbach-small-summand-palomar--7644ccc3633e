module
public import Goldbach.MarkedConditionedLarger
public import Goldbach.MarkedPointBound
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The actual normalized marked deleted square equals the sum of the
conditioned fixed-marked integer correlations at the Fourier cutoff. -/
theorem integer_marked_square_eq_fixed_correlations {N M : ℕ}
    (J : Finset ℤ) (a : ℤ) (target : ℕ → ℕ) (w χ G : ℝ → ℝ)
    (σ θ L ρ : ℝ) (b : ℕ) (ha : a ∈ J)
    (hgood : ∀ h ∈ J, shiftGoodInClass (primorial (smallRadiusCutoff L)) b h)
    (htarget : ∀ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % primorial (smallRadiusCutoff L) = b), (n:ℤ)+a = (target n:ℤ))
    (hp : ∀ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % primorial (smallRadiusCutoff L) = b), target n ≠ 0)
    (hGsupport : ∀ d : ℕ, N < d → G (Real.log d / L) = 0)
    (hL : 0 < L) (hN : Real.exp (ρ*L) ≤ N) (hNK : N^4 ≤ ⌈Real.exp (σ*L)⌉₊)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0) :
    let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % primorial (smallRadiusCutoff L) = b)
    (∑ n ∈ P, (fullPrimeMarker (target n) L G)^2 *
      (simplexDeletedWeight N n M w χ L J a)^2) / (P.card:ℝ) =
    ∑ S ∈ (J.erase a).powerset, ∑ T ∈ (J.erase a).powerset,
      integerFixedMarkedCorrelation M S.card T.card w χ G σ θ L b a S T := by
  classical
  dsimp only
  rw [integer_conditioned_marker_deleted_square_larger
    (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L))
    J a target w χ L G (primorial (smallRadiusCutoff L)) b ha hgood htarget hp hGsupport ρ hL hN hNK hχ]
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  have hmark : Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) = (fun _ : Fin (1+1) => a) := by
    funext i
    fin_cases i <;> rfl
  simp only [integerFixedMarkedCorrelation, dite_true, integerDivisorCorrelation, markedPairTest, hmark]

#print axioms integer_marked_square_eq_fixed_correlations
end GoldbachEvenClasses
