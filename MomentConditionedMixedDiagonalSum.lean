module
public import MomentConditionedMixedDiagonalPoint
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual conditioned diagonal terms sum to a binomial coefficient
and the paper's marked square coefficient, with total errors explicit. -/
theorem conditioned_marked_diagonal_subset_sum
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (a : ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      a ∉ J → 1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ S ∈ J.powersetCard j, (∀ i, markedShift a (markedSubsetList j S) i ≠ 0) ∧
        (∀ i, |markedShift a (markedSubsetList j S) i| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4:ℕ):ℝ) → 0 < Y →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let Q := (squarefreeCorrelationModuli (N^4)).filter (fun q => q.Coprime W)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |(∑ S ∈ J.powersetCard j, conditionedMarkedAllPair M N w χ G L Y P b a (S,S)) -
        ((J.card.choose j:ℕ):ℝ)*d^(j+1)*markedSquareCoefficient M j w χ G| ≤
        ((J.card.choose j:ℕ):ℝ) *
          (B*(∑ q ∈ Q, ((2^((1+1)+(j+j)))^q.primeFactors.card:ℕ) *
            maxReducedProgressionError P Y (q*W))/(Y/(Nat.totient W:ℝ)) + d^(j+1)*ε) := by
  classical
  obtain ⟨B,hB,hpoint⟩ := conditioned_marked_diagonal_subset_point M j w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨B,hB,?_⟩
  intro ε hε
  filter_upwards [hpoint ε hε] with L hL
  intro J a D N P Y b ha hD hDle hshift hN hY hp W hb hbc
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  let A : ℝ := B*(∑ q ∈ (squarefreeCorrelationModuli (N^4)).filter (fun q => q.Coprime W),
    ((2^((1+1)+(j+j)))^q.primeFactors.card:ℕ) * maxReducedProgressionError P Y (q*W)) /
      (Y/(Nat.totient W:ℝ)) + d^(j+1)*ε
  have hpnt : ∀ S ∈ J.powersetCard j,
      |conditionedMarkedAllPair M N w χ G L Y P b a (S,S) -
        d^(j+1)*markedSquareCoefficient M j w χ G| ≤ A := by
    intro S hS
    obtain ⟨hSJ,hs⟩ := Finset.mem_powersetCard.mp hS
    have haS : a ∉ S := fun h => ha (hSJ h)
    have he : markedSubsetList j S = S.orderEmbOfFin hs := by simp [markedSubsetList,hs]
    obtain ⟨hnz,hbd⟩ := hshift S hS
    rw [he] at hnz hbd
    exact hL a S hs haS D N P Y b hD hDle hnz hbd hN hY hp hb hbc
  have hsum := Finset.abs_sum_le_sum_abs (s := J.powersetCard j)
    (f := fun S => conditionedMarkedAllPair M N w χ G L Y P b a (S,S) -
      d^(j+1)*markedSquareCoefficient M j w χ G)
  have hterm := Finset.sum_le_sum hpnt
  have heq : (∑ S ∈ J.powersetCard j, (conditionedMarkedAllPair M N w χ G L Y P b a (S,S) -
      d^(j+1)*markedSquareCoefficient M j w χ G)) =
      (∑ S ∈ J.powersetCard j, conditionedMarkedAllPair M N w χ G L Y P b a (S,S)) -
        ((J.card.choose j:ℕ):ℝ)*d^(j+1)*markedSquareCoefficient M j w χ G := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  rw [heq] at hsum
  have hres := hsum.trans hterm
  simpa only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, A, d] using hres

#print axioms conditioned_marked_diagonal_subset_sum
end PrimeShifts
