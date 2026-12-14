module
public import MomentMixedDimension
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- The off-diagonal estimate applies directly to blocks of the actual
marked moment with its combined fourth-power cutoff. -/
theorem marked_offdiagonal_actual_block
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset (Finset ℤ × Finset ℤ)) (a : ℤ)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ p ∈ Q, (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4 : ℕ) : ℝ) → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+k)) (N^4), |markedPairTest M j k w χ G L d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |∑ p ∈ Q, markedAllPairCorrelation M N w χ G L Y P a p| ≤
      ∑ p ∈ Q, (B * (∑ q ∈ squarefreeCorrelationModuli (N^4),
          ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ))‖ / Real.sqrt L)) := by
  obtain ⟨C,b,hC,hbound⟩ := marked_offdiagonal_correlation_sum
    M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hbound] with L hL
  intro Q a D N P Y B E hdim hD hDexp hshift hN hY hB htest hE hP hAP
  have h := hL Q a D (N^4) P Y B E hdim hD hDexp hshift hN hY hB htest hE hP hAP
  have he : (∑ p ∈ Q, markedAllPairCorrelation M N w χ G L Y P a p) =
      ∑ p ∈ Q, divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+k)) (N^4))
        (markedPairShift j k a p) (markedPairTest M j k w χ G L) / Y := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hs,ht,_⟩ := hdim p hp
    exact marked_correlation_fixed_dimension M N j k w χ G L Y P a p.1 p.2 hs ht
  rw [he]
  exact h

/-- The diagonal subset estimate also applies to the actual marked-moment
blocks, with their original fourth-power cutoff. -/
theorem marked_diagonal_actual_block
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (a : ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      a ∉ J → 1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ S ∈ J.powersetCard j, (∀ t, markedShift a (markedSubsetList j S) t ≠ 0) ∧
        (∀ t, |markedShift a (markedSubsetList j S) t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4 : ℕ) : ℝ) → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+j)) (N^4), |markedCorrelationTest M j w χ G L d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |(∑ S ∈ J.powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S)) -
        (∑ S ∈ J.powersetCard j, ((markedScale L a (markedSubsetList j S) * markedSingular a (markedSubsetList j S)) * (markedSquareCoefficient M j w χ G : ℂ)).re)| ≤
      ∑ S ∈ J.powersetCard j, (B * (∑ q ∈ squarefreeCorrelationModuli (N^4),
          ((2 ^ ((1+1)+(j+j))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖markedScale L a (markedSubsetList j S)‖ / Real.sqrt L)) := by
  obtain ⟨C,b,hC,hbound⟩ := mixed_diagonal_subset_sum
    M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hbound] with L hL
  intro J a D N P Y B E ha hD hDexp hshift hN hY hB htest hE hP hAP
  have h := hL J a D (N^4) P Y B E ha hD hDexp hshift hN hY hB htest hE hP hAP
  have he : (∑ S ∈ J.powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S)) =
      ∑ S ∈ J.powersetCard j, divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+j)) (N^4))
        (markedShift a (markedSubsetList j S)) (markedCorrelationTest M j w χ G L) / Y := by
    apply Finset.sum_congr rfl
    intro S hS
    have hs := (Finset.mem_powersetCard.mp hS).2
    exact marked_correlation_diagonal_fixed M N j w χ G L Y P a S hs
  rw [he]
  exact h

#print axioms marked_diagonal_actual_block
#print axioms marked_offdiagonal_actual_block
end PrimeShifts
