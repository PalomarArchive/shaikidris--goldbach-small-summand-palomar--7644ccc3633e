module
public import MomentDimensionEnvelopes
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Concrete progression and size inputs needed by the fixed-dimension
envelopes. No claim that these inputs hold is included in this definition. -/
structure MomentEnvelopeInput (j k : ℕ) (ρ C₀ L : ℝ) (J : Finset ℤ)
    (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ) : Prop where
  listSize : (J.card : ℝ) ≤ C₀*L
  scale : L ≤ z
  shiftPositive : 1 ≤ D
  shiftBound : (D : ℝ) ≤ Real.exp L
  cutoff : Real.exp ((ρ+ρ)*L) ≤ N*N
  cutoffLarge : 2 ≤ N*N
  logLarge : 1 ≤ Real.log (N*N)
  sourcePositive : 0 < Y
  zLarge : 1 ≤ z
  logBound : Real.log (N*N) ≤ z
  coeffNonneg : 0 ≤ A
  coeffBound : A ≤ Y*z^R
  errorNonneg : ∀ q, 0 ≤ E q
  errorPoint : ∀ q ∈ squarefreeCorrelationModuli (N*N), E q ≤ A/q
  errorSum : (∑ q ∈ squarefreeCorrelationModuli (N*N), E q) ≤
    Y / z^(2*(j+k+1)+R+⌈((2:ℝ)^(j+k))^2⌉₊)
  primes : ∀ p ∈ P, p.Prime ∧ N*N < p
  progression : ∀ q ∈ squarefreeCorrelationModuli (N*N), ∀ a < q, a.Coprime q →
    |logPrimeResidue P q a - Y / q.totient| ≤ E q
  shifts : ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ⊆ J → T ⊆ J →
    (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
    (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)

/-- The concrete second moment has the diagonal main term whenever the
explicit fixed-dimensional progression inputs hold eventually. -/
theorem normalized_second_moment_under_progression_inputs
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ) (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hinputs : ∀ j ≤ M, ∀ k ≤ M, ∀ᶠ L : ℝ in atTop,
      ∃ (D : ℤ) (A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
        MomentEnvelopeInput j k ρ C₀ L (J L) D (N L) (P L) (Y L) A z E R) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L -
      ∑ j ∈ Finset.range (M+1), momentDimensionMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply normalized_second_moment_of_dimension_limits M w χ ρ J N P Y hcut hbase
  · intro j hj
    obtain ⟨C,B,Cd,b,hC,hB,hCd,hcorr⟩ :=
      moment_dimension_block_diagonal_envelope M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish C₀ hC₀
    apply offdiagonal_of_eventual_envelope_tendsto (j+j) b C (B * Real.sqrt Cd) C₀
    filter_upwards [hcorr, hinputs j hj j hj] with L hL hdata
    obtain ⟨D,A,z,E,R,h⟩ := hdata
    exact hL (J L) D (N L) (P L) (Y L) A z E R h.listSize h.scale
      h.shiftPositive h.shiftBound h.cutoff h.cutoffLarge h.logLarge h.sourcePositive h.zLarge h.logBound
      h.coeffNonneg h.coeffBound h.errorNonneg h.errorPoint h.errorSum h.primes h.progression h.shifts
  · intro j hj k hk hjk
    obtain ⟨C,B,Cd,b,hC,hB,hCd,hcorr⟩ :=
      moment_dimension_block_offdiagonal_envelope M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish C₀ hC₀ hjk
    apply offdiagonal_of_eventual_envelope_tendsto (j+k) b C (B * Real.sqrt Cd) C₀
    filter_upwards [hcorr, hinputs j hj k hk] with L hL hdata
    obtain ⟨D,A,z,E,R,h⟩ := hdata
    exact hL (J L) D (N L) (P L) (Y L) A z E R h.listSize h.scale
      h.shiftPositive h.shiftBound h.cutoff h.cutoffLarge h.logLarge h.sourcePositive h.zLarge h.logBound
      h.coeffNonneg h.coeffBound h.errorNonneg h.errorPoint h.errorSum h.primes h.progression h.shifts

#print axioms normalized_second_moment_under_progression_inputs
end PrimeShifts
