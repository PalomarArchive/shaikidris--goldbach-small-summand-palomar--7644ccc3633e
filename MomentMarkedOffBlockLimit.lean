module
public import MomentMarkedSaving
public import MomentMixedDimensionLimits
public import MomentDimensionEnvelopes
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- Unequal subset dimensions give an off-diagonal family without the
marked shift in either subset. -/
theorem marked_dimension_pair_offdiagonal (J : Finset ℤ) (a : ℤ) (j k : ℕ)
    (ha : a ∉ J) (hjk : j ≠ k) :
    ∀ p ∈ dimensionPairFamily J j k,
      p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2 := by
  classical
  intro p hp
  have ⟨hs,ht,hne⟩ := dimension_pair_family_offdiagonal J j k hjk p hp
  have ⟨hS,hT⟩ := Finset.mem_product.mp (dimension_pair_family_subset J j k hp)
  exact ⟨hs,ht,fun h => ha (Finset.mem_powerset.mp hS h),
    fun h => ha (Finset.mem_powerset.mp hT h),hne⟩

/-- The actual mixed moment dimension block is the sum over its pair family. -/
theorem marked_dimension_block_eq_pair_sum (M j k : ℕ) (w χ G : ℝ → ℝ)
    (J : Finset ℤ) (a : ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) (ha : a ∉ J) :
    markedMomentDimensionBlock M j k w χ G J a N P Y L =
      ∑ p ∈ dimensionPairFamily J j k, markedAllPairCorrelation M N w χ G L Y P a p := by
  classical
  simp only [markedMomentDimensionBlock, Finset.erase_eq_of_notMem ha,
    dimensionPairFamily, Finset.product_eq_sprod, Finset.sum_product]

/-- A fixed unequal-dimension actual marked block has a uniform vanishing
envelope under the explicit progression-saving input. -/
theorem marked_unequal_dimension_block_envelope
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hjk : j ≠ k) :
    ∃ C B Cd : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ Cd ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (a : ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ)
      (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      a ∉ J → (J.card : ℝ) ≤ C₀*L → L ≤ z → 1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ p ∈ dimensionPairFamily J j k,
        (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4 : ℕ) : ℝ) →
      2 ≤ N^4 → 1 ≤ Real.log ((N^4 : ℕ) : ℝ) → 0 < Y → 1 ≤ z → Real.log ((N^4 : ℕ) : ℝ) ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli (N^4), E q) ≤
        Y / z^(2*(j+k+1)+R+⌈((2:ℝ)^((1+1)+(j+k)))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |markedMomentDimensionBlock M j k w χ G J a N P Y L| ≤
        (C₀^(j+k) * (B * Real.sqrt Cd)) / L +
        (C * ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L) := by
  obtain ⟨C,B,Cd,b,hC,hB,hCd,hcorr⟩ := marked_offdiagonal_vanishing_envelope
    M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ hC₀
  refine ⟨C,B,Cd,b,hC,hB,hCd,?_⟩
  filter_upwards [hcorr] with L hL
  intro J a D N P Y A z E R ha hKL hLz hD hDexp hshift hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP
  rw [marked_dimension_block_eq_pair_sum M j k w χ G J a N P Y L ha]
  exact hL J (dimensionPairFamily J j k) a D N P Y A z E R ha
    (dimension_pair_family_subset J j k) (marked_dimension_pair_offdiagonal J a j k ha hjk)
    hKL hLz hD hDexp hshift hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP

/-- The unequal-dimension block tends to zero when the explicit admissibility
and progression-saving conditions hold eventually. -/
theorem marked_unequal_dimension_block_tendsto
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hjk : j ≠ k)
    (J : ℝ → Finset ℤ) (a : ℝ → ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      a L ∉ J L ∧ ((J L).card : ℝ) ≤ C₀*L ∧ L ≤ z L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧
      (∀ p ∈ dimensionPairFamily (J L) j k,
        (∀ t, markedPairShift j k (a L) p t ≠ 0) ∧ (∀ t, |markedPairShift j k (a L) p t| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4 : ℕ) : ℝ) ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4 : ℕ) : ℝ) ∧ 0 < Y L ∧ 1 ≤ z L ∧
      Real.log (((N L)^4 : ℕ) : ℝ) ≤ z L ∧ 0 ≤ A L ∧ A L ≤ Y L*(z L)^R ∧
      (∀ q, 0 ≤ E L q) ∧ (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q ≤ A L/q) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), E L q) ≤
        Y L / (z L)^(2*(j+k+1)+R+⌈((2:ℝ)^((1+1)+(j+k)))^2⌉₊) ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      (∀ q ∈ squarefreeCorrelationModuli ((N L)^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue (P L) q c - Y L / q.totient| ≤ E L q)) :
    Tendsto (fun L : ℝ => markedMomentDimensionBlock M j k w χ G (J L) (a L)
      (N L) (P L) (Y L) L) atTop (𝓝 0) := by
  obtain ⟨C,B,Cd,b,hC,hB,hCd,hcorr⟩ := marked_unequal_dimension_block_envelope
    M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs C₀ hC₀ hjk
  apply offdiagonal_of_eventual_envelope_tendsto (j+k) b C (B*Real.sqrt Cd) C₀
  filter_upwards [hcorr,hdata] with L hL hdataL
  rcases hdataL with ⟨ha,hKL,hLz,hD,hDexp,hshift,hN,hN2,hlog,hY,hz,hlogz,hA,hAbound,hE,hpoint,hsum,hP,hAP⟩
  exact hL (J L) (a L) (D L) (N L) (P L) (Y L) (A L) (z L) (E L) R
    ha hKL hLz hD hDexp hshift hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP

#print axioms marked_unequal_dimension_block_tendsto
#print axioms marked_unequal_dimension_block_envelope
#print axioms marked_dimension_block_eq_pair_sum
end PrimeShifts
