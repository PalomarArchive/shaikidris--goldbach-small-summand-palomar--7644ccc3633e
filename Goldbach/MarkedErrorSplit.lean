module
public import Goldbach.MarkedSquareBlocks
public import Goldbach.MarkedDimensionSplit
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The actual normalized marked deleted square equals the sum of the
conditioned fixed-marked integer correlations at the Fourier cutoff. -/
theorem integer_marked_square_error_split {N M : ℕ}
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
      (simplexDeletedWeight N n M w χ L J a)^2) / (P.card:ℝ) -
      ∑ j ∈ Finset.range (M+1),
        (((J.erase a).card.choose j:ℕ):ℝ) *
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1) *
            markedSquareCoefficient M j w χ G =
    (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      integerMarkedOffBlock M j k w χ G (J.erase a) σ θ L b a) +
    ∑ j ∈ Finset.range (M+1),
      (integerMarkedDiagBlock M j w χ G (J.erase a) σ θ L b a -
        (((J.erase a).card.choose j:ℕ):ℝ) *
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1) *
            markedSquareCoefficient M j w χ G) := by
  classical
  dsimp only
  rw [integer_marked_square_split_blocks (N := N) (M := M) J a target w χ G σ θ L ρ b ha
    hgood htarget hp hGsupport hL hN hNK hχ]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hdiag : (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      if j = k then integerMarkedDiagBlock M j w χ G (J.erase a) σ θ L b a else 0) =
      ∑ j ∈ Finset.range (M+1), integerMarkedDiagBlock M j w χ G (J.erase a) σ θ L b a := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [hj]
  rw [hdiag]
  ring

#print axioms integer_marked_square_error_split
end GoldbachEvenClasses
