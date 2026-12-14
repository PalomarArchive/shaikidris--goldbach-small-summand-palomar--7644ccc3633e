module
public import SmallRadiusBudget
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The class-conditioned second moment follows from ordinary unweighted
progression savings for the relevant finite orders, with all cutoff and
normalization losses explicit. -/
theorem small_radius_moment_of_unweighted_savings
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (X Y K N : ℝ → ℕ)
    (P : ℝ → Finset ℕ) (b : ℝ → ℕ)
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
      2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ L ∧
      Real.log (K L) ≤ L ∧ Real.log (X L+Y L) ≤ L ∧ K L ≤ Y L ∧
      N L*N L*W ≤ K L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) ∧
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / L^(2*((3*s+3)+1)+3+⌈((2:ℝ)^s)^2⌉₊)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((Y L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply conditioned_second_moment_of_unweighted_savings M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D X Y K N P b (fun L => L) (fun s => 3*s+3) tendsto_id hbase hdata
  intro s hs
  filter_upwards [hsaving s hs, hdata, eventually_ge_atTop (3:ℝ)] with L ht hd hL
  rcases ht with ⟨hK,hlog,hL1,hlogK,htop,hKY,hNK,hP,hsum⟩
  rcases hd with ⟨_,hD,hDL,hshift,_,_,_,_,_,_⟩
  exact ⟨hK,hlog,hL1,hlogK,htop,hKY,hNK,hP,hsum,
    small_radius_actual_power_budget s L (J L) (D L) hL hD hDL (fun a ha => (hshift a ha).2)⟩

#print axioms small_radius_moment_of_unweighted_savings
end PrimeShifts
