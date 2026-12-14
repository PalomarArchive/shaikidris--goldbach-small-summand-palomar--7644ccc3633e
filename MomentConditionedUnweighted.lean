module
public import ConditionedWeightedTransfer
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The class-conditioned second moment follows from ordinary unweighted
progression savings for the relevant finite orders, with all cutoff and
normalization losses explicit. -/
theorem conditioned_second_moment_of_unweighted_savings
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (X Y K N : ℝ → ℕ)
    (P : ℝ → Finset ℕ) (b : ℝ → ℕ) (z : ℝ → ℝ) (budget : ℕ → ℕ)
    (hz : Tendsto z atTop atTop)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp ((ρ+ρ)*L) ≤ (N L)*(N L) ∧ 0 < (Y L:ℝ) ∧
      (∀ p ∈ P L, p.Prime ∧ N L*N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hsaving : ∀ s ≤ M+M, ∀ᶠ L : ℝ in atTop,
      let W := primorial (smallRadiusCutoff L)
      2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ z L ∧
      Real.log (K L) ≤ z L ∧ Real.log (X L+Y L) ≤ z L ∧ K L ≤ Y L ∧
      N L*N L*W ≤ K L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) ∧
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / (z L)^(2*(budget s+1)+3+⌈((2:ℝ)^s)^2⌉₊) ∧
      ((J L).card:ℝ)^s * (Nat.totient W:ℝ) ≤ (z L)^(budget s)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((Y L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply conditioned_second_moment_of_pair_savings M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D N P (fun L => (Y L:ℝ)) b hbase hdata
  intro j hj k hk
  have hs : j+k ≤ M+M := Nat.add_le_add hj hk
  obtain ⟨C,hC,htransfer⟩ := conditioned_pair_saving_of_unweighted (j+k) (budget (j+k))
  apply htransfer J X Y K N P z hz
  filter_upwards [hsaving (j+k) hs, hz.eventually (eventually_ge_atTop C)] with L hd hCz
  rcases hd with ⟨hK,hlog,hz1,hlogz,htop,hKY,hNK,hP,hsum,hscale⟩
  exact ⟨hK,hlog,hz1,hCz,hlogz,htop,hKY,hNK,hP,hsum,hscale⟩

#print axioms conditioned_second_moment_of_unweighted_savings
end PrimeShifts
