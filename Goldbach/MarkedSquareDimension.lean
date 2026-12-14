module
public import Goldbach.MarkedDimension
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The actual normalized marked deleted square equals the sum of the
conditioned fixed-marked integer correlations at the Fourier cutoff. -/
theorem integer_marked_square_by_dimension {N M : ℕ}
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
    ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ S ∈ (J.erase a).powerset.filter (fun S => S.card = j),
      ∑ T ∈ (J.erase a).powerset.filter (fun T => T.card = k),
        integerFixedMarkedCorrelation M S.card T.card w χ G σ θ L b a S T := by
  dsimp only
  rw [integer_marked_square_eq_fixed_correlations (N := N) (M := M) J a target w χ G σ θ L ρ b ha
    hgood htarget hp hGsupport hL hN hNK hχ]
  exact integer_marked_correlations_by_dimension M w χ G σ θ L b a (J.erase a)

#print axioms integer_marked_square_by_dimension
end GoldbachEvenClasses
