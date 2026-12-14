module
public import MomentMarkedSumControl
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- The actual fixed-dimension off-diagonal errors sum to o(1) over O(L)
marked shifts when the explicit admissibility and progression savings hold
uniformly for every marked shift. -/
theorem marked_offdiagonal_total_tendsto
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (J : ℝ → Finset ℤ) (Q : ℝ → ℤ → Finset (Finset ℤ × Finset ℤ))
    (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ)
    (hsize : ∀ᶠ L : ℝ in atTop, ((J L).card : ℝ) ≤ K*L)
    (hdata : ∀ᶠ L : ℝ in atTop, ∀ a ∈ J L,
      Q L a ⊆ ((J L).erase a).powerset.product ((J L).erase a).powerset ∧
      (∀ p ∈ Q L a, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) ∧
      (((J L).erase a).card : ℝ) ≤ C₀*L ∧ L ≤ z L ∧
      1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧
      (∀ p ∈ Q L a, (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4 : ℕ) : ℝ) ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4 : ℕ) : ℝ) ∧ 0 < Y L ∧ 1 ≤ z L ∧
      Real.log (((N L)^4 : ℕ) : ℝ) ≤ z L ∧ 0 ≤ A L ∧ A L ≤ Y L*(z L)^R ∧
      (∀ q, 0 ≤ E L q) ∧ (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q ≤ A L/q) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+k+2)+R+⌈((2:ℝ)^((1+1)+(j+k)))^2⌉₊) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue (P L) q c - Y L / q.totient| ≤ E L q)) :
    Tendsto (fun L : ℝ => ∑ a ∈ J L, ∑ p ∈ Q L a,
      markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a p) atTop (𝓝 0) := by
  obtain ⟨C,B,Cd,b,hC,hB,hCd,hcorr⟩ := marked_offdiagonal_summable_envelope
    M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ hC₀
  apply marked_uniform_errors_sum_tendsto (j+k) b C (B*Real.sqrt Cd) C₀ K
    hC (by positivity) hC₀ hK J _ hsize
  filter_upwards [hcorr,hdata] with L hL hdataL
  intro a ha
  rcases hdataL a ha with ⟨hQ,hdim,hKL,hLz,hD,hDexp,hshift,hN,hN2,hlog,hY,hz,hlogz,hA,hAbound,hE,hpoint,hsum,hP,hAP⟩
  exact hL ((J L).erase a) (Q L a) a (D L) (N L) (P L) (Y L) (A L) (z L) (E L) R
    (Finset.notMem_erase a (J L)) hQ hdim hKL hLz hD hDexp hshift hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP

/-- The actual fixed-dimension diagonal errors also sum to o(1) over O(L)
marked shifts under uniform admissibility and progression saving. -/
theorem marked_diagonal_total_error_tendsto
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ K : ℝ) (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ)
    (hsize : ∀ᶠ L : ℝ in atTop, ((J L).card : ℝ) ≤ K*L)
    (hdata : ∀ᶠ L : ℝ in atTop, ∀ a ∈ J L,
      (((J L).erase a).card : ℝ) ≤ C₀*L ∧ L ≤ z L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧
      (∀ S ∈ ((J L).erase a).powersetCard j, (∀ t, markedShift a (markedSubsetList j S) t ≠ 0) ∧
        (∀ t, |markedShift a (markedSubsetList j S) t| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4 : ℕ) : ℝ) ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4 : ℕ) : ℝ) ∧ 0 < Y L ∧ 1 ≤ z L ∧
      Real.log (((N L)^4 : ℕ) : ℝ) ≤ z L ∧ 0 ≤ A L ∧ A L ≤ Y L*(z L)^R ∧
      (∀ q, 0 ≤ E L q) ∧ (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q ≤ A L/q) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+2)+R+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue (P L) q c - Y L / q.totient| ≤ E L q)) :
    Tendsto (fun L : ℝ => ∑ a ∈ J L,
      ((∑ S ∈ ((J L).erase a).powersetCard j,
          markedAllPairCorrelation M (N L) w χ G L (Y L) (P L) a (S,S)) -
       (∑ S ∈ ((J L).erase a).powersetCard j,
          ((markedScale L a (markedSubsetList j S) * markedSingular a (markedSubsetList j S)) *
            (markedSquareCoefficient M j w χ G : ℂ)).re))) atTop (𝓝 0) := by
  obtain ⟨C,B,Cd,b,hC,hB,hCd,hcorr⟩ := marked_diagonal_summable_envelope
    M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ hC₀
  have hc0 : 0 ≤ C * C₀^j := mul_nonneg hC (pow_nonneg hC₀ j)
  have hd0 : 0 ≤ C₀^j * (B * Real.sqrt Cd) := by positivity
  apply marked_uniform_errors_sum_tendsto 0 b (C*C₀^j) (C₀^j*(B*Real.sqrt Cd)) 0 K
    hc0 hd0 (by positivity) hK J _ hsize
  filter_upwards [hcorr,hdata] with L hL hdataL
  intro a ha
  rcases hdataL a ha with ⟨hKL,hLz,hD,hDexp,hshift,hN,hN2,hlog,hY,hz,hlogz,hA,hAbound,hE,hpoint,hsum,hP,hAP⟩
  have hh := hL ((J L).erase a) a (D L) (N L) (P L) (Y L) (A L) (z L) (E L) R
    (Finset.notMem_erase a (J L)) hKL hLz hD hDexp hshift hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP
  simpa using hh

#print axioms marked_diagonal_total_error_tendsto
#print axioms marked_offdiagonal_total_tendsto
end PrimeShifts
