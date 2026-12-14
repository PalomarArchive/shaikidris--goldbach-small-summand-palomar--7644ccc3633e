module
public import MomentFourthInterval
public import ProgressionConstantNormalization
public import SmallRadiusDistributionTransfer
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- An all-powers discrepancy estimate with implicit constants gives the
actual fourth-moment bound on the displayed interval family. -/
theorem normalized_fourth_moment_of_bigO_savings
    (M : ℕ) (w χ : ℝ → ℝ) (ρ A C₀ : ℝ)
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (K N X Y : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L ∧
      3 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ Real.log (2*(D L:ℝ)) ≤ A*K L ∧
      ((J L).card:ℝ) * ((∏ p ∈ primeCutoff (K L), (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ ∧
      ((J L).card:ℝ) ≤ C₀*L ∧ 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4:ℕ):ℝ) ∧ 1 ≤ 2*L ∧
      Real.log (((N L)^4:ℕ):ℝ) ≤ 2*L ∧ Real.log (X L+Y L) ≤ 2*L ∧ (N L)^4 ≤ Y L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L ∧ (N L)^4 < p) ∧
      (∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hBV : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), maxReducedProgressionError (P L) (Y L) q) ≤
        C * ((Y L:ℝ) / L^T)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      |(∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^4) / (Y L:ℝ)| ≤ H := by
  obtain ⟨H,hH,hbound⟩ := normalized_fourth_moment_of_interval_saving M w χ ρ A C₀ hρ hA hC₀ hw hwcompact hχ hcut
  have hnorm := normalize_progression_savings Y (fun L => (N L)^4) P hBV
  have hsave := unweighted_savings_at_doubled_scale Y (fun L => (N L)^4) P hnorm
    (2*(4*M+1)+3+⌈((2:ℝ)^(4*M))^2⌉₊)
  refine ⟨H,hH,?_⟩
  filter_upwards [hbound,hdata,hsave] with L hb hd hs
  rcases hd with ⟨hnz,hD,hsh,hDexp,hK,hlogK,hscale,hsize,hKL,hL,hN,hN2,hlogN,hz,hlogz,htop,hNY,hP,htarget⟩
  exact hb (J L) (D L) (K L) (N L) (X L) (Y L) (P L) (2*L)
    hnz hD hsh hDexp hK hlogK hscale hsize hKL (by linarith) hL hN hN2 hlogN hz hlogz htop hNY hP htarget hs

#print axioms normalized_fourth_moment_of_bigO_savings
end PrimeShifts
