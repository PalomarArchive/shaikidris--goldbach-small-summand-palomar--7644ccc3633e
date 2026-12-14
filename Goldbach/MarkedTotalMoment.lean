module
public import Goldbach.MarkedSummedLimits
public import Goldbach.MarkedCountReindex
public import Goldbach.MarkedErrorSplit
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- Summing the actual marked squares gives the fixed-cutoff diagonal main
term with the exact marker multiplicity, under the displayed hypotheses. -/
theorem integer_total_marked_moment (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (b : ℝ → ℕ)
    (target : ℝ → ℤ → ℕ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ b L < primorial (smallRadiusCutoff L) ∧ 1 ≤ D L ∧
      (D L:ℝ) ≤ Real.exp L ∧ (D L:ℝ) ≤ L^4 ∧
      (∀ x ∈ J L, x ≠ 0 ∧ |x| ≤ D L) ∧
      ((J L).card:ℝ) * (((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧ (N L)^4 ≤ ⌈Real.exp (σ*L)⌉₊ ∧
      (∀ x ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) x) ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, ∀ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L),
          (n:ℤ)+a = (target L a n:ℤ) ∧ target L a n ≠ 0)) :
    Tendsto (fun L : ℝ =>
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L)
      let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ)/
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
      (∑ a ∈ J L, (∑ n ∈ P, (fullPrimeMarker (target L a n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2) / (P.card:ℝ)) -
      ∑ j ∈ Finset.range (M+1), (j+1:ℝ) * (((J L).card.choose (j+1):ℕ):ℝ) *
        d^(j+1) * markedSquareCoefficient M j w χ G) atTop (𝓝 0) := by
  classical
  have limits (j k : ℕ) := integer_marked_summed_block_limits σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k w χ G ρ r C₀ hρ hr hC₀ hw hwc hχ hcut hvanish hG hGc hGs hbudget J D b hdata
  have ho : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ a ∈ J L, integerMarkedOffBlock M j k w χ G ((J L).erase a) σ θ L (b L) a) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj =>
      tendsto_finsetSum (Finset.range (M+1)) (fun k hk => (limits j k).1))
  have hd : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1), ∑ a ∈ J L,
      (integerMarkedDiagBlock M j w χ G ((J L).erase a) σ θ L (b L) a -
        (((J L).erase a).card.choose j:ℝ) *
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1) *
            markedSquareCoefficient M j w χ G)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (M+1)) (fun j hj => (limits j j).2)
  have hsum := ho.add hd
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hbase] with L ⟨hL,hN,hNK,hgood,hGsupport,htarget⟩
  dsimp only
  let main : ℕ → ℤ → ℝ := fun j a =>
    (((J L).erase a).card.choose j:ℝ) *
      (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1) *
        markedSquareCoefficient M j w χ G
  have hmain (j : ℕ) : (∑ a ∈ J L, main j a) =
      (j+1:ℝ)*(((J L).card.choose (j+1):ℕ):ℝ) *
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1) *
          markedSquareCoefficient M j w χ G := by
    dsimp [main]
    rw [← Finset.sum_mul, ← Finset.sum_mul, marked_erase_choose_sum]
  have hmainall : (∑ a ∈ J L, ∑ j ∈ Finset.range (M+1), main j a) =
      ∑ j ∈ Finset.range (M+1), (j+1:ℝ)*(((J L).card.choose (j+1):ℕ):ℝ) *
        (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1) *
          markedSquareCoefficient M j w χ G := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j hj => hmain j)
  have hpoint : ∀ a ∈ J L,
      (∑ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L),
        (fullPrimeMarker (target L a n) L G)^2 * (simplexDeletedWeight (N L) n M w χ L (J L) a)^2) /
          (((Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
            (fun n => n % primorial (smallRadiusCutoff L) = b L)).card:ℝ) -
        ∑ j ∈ Finset.range (M+1), main j a =
      (∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        integerMarkedOffBlock M j k w χ G ((J L).erase a) σ θ L (b L) a) +
      ∑ j ∈ Finset.range (M+1), (integerMarkedDiagBlock M j w χ G ((J L).erase a) σ θ L (b L) a - main j a) := by
    intro a ha
    exact integer_marked_square_error_split (N := N L) (M := M) (J L) a (target L a) w χ G σ θ L ρ (b L)
      ha hgood (fun n hn => (htarget a ha n hn).1) (fun n hn => (htarget a ha n hn).2) hGsupport hL hN hNK hcut
  have he := Finset.sum_congr rfl hpoint
  simp only [Finset.sum_add_distrib] at he
  rw [Finset.sum_sub_distrib, hmainall] at he
  have hoffcomm : (∑ a ∈ J L, ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      integerMarkedOffBlock M j k w χ G ((J L).erase a) σ θ L (b L) a) =
      ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1), ∑ a ∈ J L,
        integerMarkedOffBlock M j k w χ G ((J L).erase a) σ θ L (b L) a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
  have hdiagcomm : (∑ a ∈ J L, ∑ j ∈ Finset.range (M+1),
      (integerMarkedDiagBlock M j w χ G ((J L).erase a) σ θ L (b L) a - main j a)) =
      ∑ j ∈ Finset.range (M+1), ∑ a ∈ J L,
        (integerMarkedDiagBlock M j w χ G ((J L).erase a) σ θ L (b L) a - main j a) := Finset.sum_comm
  rw [hoffcomm,hdiagcomm] at he
  exact he.symm

#print axioms integer_total_marked_moment
end GoldbachEvenClasses
