module
public import MomentConditionedMixedPairSaving
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The conditioned marked moment under one family of unweighted global
progression savings, with the N^4 W cutoff and all scale losses explicit. -/
theorem conditioned_marked_moment_of_unweighted_savings
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℕ) (b : ℝ → ℕ)
    (target : ℝ → ℤ → ℕ → ℕ) (X K : ℝ → ℕ) (z : ℝ → ℝ) (budget : ℕ → ℕ)
    (hz : Tendsto z atTop atTop)
    (hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
          (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
          target L a n ≠ 0)))
    (hdata : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4:ℕ):ℝ) ∧ 0 < (Y L:ℝ) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hsaving : ∀ s ≤ (1+1)+(M+M), ∀ᶠ L : ℝ in atTop,
      let W := primorial (smallRadiusCutoff L)
      2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ z L ∧
      Real.log (K L) ≤ z L ∧ Real.log (X L+Y L) ≤ z L ∧ K L ≤ Y L ∧
      (N L)^4*W ≤ K L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) ∧
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / (z L)^(2*(budget s+1)+3+⌈((2:ℝ)^s)^2⌉₊) ∧
      ((J L).card:ℝ)^s * (Nat.totient W:ℝ) ≤ (z L)^(budget s)) :
    Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
          (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) /
          ((Y L:ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ Finset.range (M+1),
        (j+1:ℝ)*(((J L).card.choose (j+1):ℕ):ℝ)*
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
          markedSquareCoefficient M j w χ G) atTop (𝓝 0) := by
  apply conditioned_marked_moment_of_pair_savings M w χ G ρ r C₀ hρ hr hC₀
    hw hwcompact hχ hcut hvanish hG hGc hGs J D N P (fun L => (Y L:ℝ)) b target hbase hdata
  intro j hj k hk
  let s := (1+1)+(j+k)
  have hs : s ≤ (1+1)+(M+M) := by dsimp [s]; omega
  obtain ⟨C,hC,htransfer⟩ := conditioned_pair_saving_of_unweighted s (budget s)
  apply htransfer J X Y K (fun L => (N L)^2) P z hz
  filter_upwards [hsaving s hs, hz.eventually (eventually_ge_atTop C)] with L hd hCz
  rcases hd with ⟨hK,hlog,hz1,hlogz,htop,hKY,hNK,hP,hsum,hscale⟩
  refine ⟨hK,hlog,hz1,hCz,hlogz,htop,hKY,?_,hP,hsum,hscale⟩
  convert hNK using 1 <;> ring

#print axioms conditioned_marked_moment_of_unweighted_savings
end PrimeShifts
