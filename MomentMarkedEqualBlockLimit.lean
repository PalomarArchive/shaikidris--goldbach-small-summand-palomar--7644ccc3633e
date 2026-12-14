module
public import MomentMarkedBlockSplit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- An actual equal-dimension marked block converges to its evaluated main
term when the stated admissibility and progression savings hold eventually. -/
theorem marked_equal_dimension_block_tendsto
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (J : ℝ → Finset ℤ) (a : ℝ → ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      a L ∉ J L ∧ ((J L).card : ℝ) ≤ C₀*L ∧ L ≤ z L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧
      (∀ S ∈ (J L).powersetCard j, (∀ t, markedShift (a L) (markedSubsetList j S) t ≠ 0) ∧
        (∀ t, |markedShift (a L) (markedSubsetList j S) t| ≤ D L)) ∧
      (∀ p ∈ markedEqualDimensionOffPairs (J L) j,
        (∀ t, markedPairShift j j (a L) p t ≠ 0) ∧ (∀ t, |markedPairShift j j (a L) p t| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4 : ℕ) : ℝ) ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4 : ℕ) : ℝ) ∧ 0 < Y L ∧ 1 ≤ z L ∧
      Real.log (((N L)^4 : ℕ) : ℝ) ≤ z L ∧ 0 ≤ A L ∧ A L ≤ Y L*(z L)^R ∧
      (∀ q, 0 ≤ E L q) ∧ (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q ≤ A L/q) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+j+1)+R+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+1)+R+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue (P L) q c - Y L / q.totient| ≤ E L q)) :
    Tendsto (fun L : ℝ => markedMomentDimensionBlock M j j w χ G (J L) (a L)
      (N L) (P L) (Y L) L - markedMomentDimensionMain M j w χ G (J L) (a L) L) atTop (𝓝 0) := by
  obtain ⟨Co,Bo,Cdo,Cd,Bd,Cdd,bo,bd,hCo,hBo,hCdo,hCd,hBd,hCdd,hcorr⟩ :=
    marked_equal_dimension_vanishing_envelope M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ hC₀
  have ho : Tendsto (fun L : ℝ => (C₀^(j+j) * (Bo * Real.sqrt Cdo)) / L +
      (Co * ∑ t ∈ Finset.range (j+j+1), (4*C₀)^t) * ((Real.log L)^bo / Real.sqrt L)) atTop (𝓝 0) :=
    offdiagonal_fixed_envelope_tendsto (j+j) bo Co (Bo*Real.sqrt Cdo) C₀
  have hd1 : Tendsto (fun L : ℝ => (C₀^j * (Bd * Real.sqrt Cdd)) / L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0))
  have hd2 : Tendsto (fun L : ℝ => (Cd * C₀^j) * ((Real.log L)^bd / Real.sqrt L)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (moment_log_pow_div_sqrt_tendsto bd)
  have henvelope : Tendsto (fun L : ℝ =>
      ((C₀^(j+j) * (Bo * Real.sqrt Cdo)) / L +
        (Co * ∑ t ∈ Finset.range (j+j+1), (4*C₀)^t) * ((Real.log L)^bo / Real.sqrt L)) +
      ((C₀^j * (Bd * Real.sqrt Cdd)) / L +
        (Cd * C₀^j) * ((Real.log L)^bd / Real.sqrt L))) atTop (𝓝 0) := by
    simpa using ho.add (by simpa using hd1.add hd2)
  apply squeeze_zero_norm' _ henvelope
  filter_upwards [hcorr,hdata] with L hL hdataL
  rcases hdataL with ⟨ha,hKL,hLz,hD,hDexp,hshiftD,hshiftO,hN,hN2,hlog,hY,hz,hlogz,hA,hAbound,hE,hpoint,hsumO,hsumD,hP,hAP⟩
  simpa only [Real.norm_eq_abs] using hL (J L) (a L) (D L) (N L) (P L) (Y L) (A L) (z L) (E L) R
    ha hKL hLz hD hDexp hshiftD hshiftO hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsumO hsumD hP hAP

#print axioms marked_equal_dimension_block_tendsto
end PrimeShifts
