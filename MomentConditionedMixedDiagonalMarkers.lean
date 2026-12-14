module
public import MomentConditionedMixedDiagonalSum
public import MomentMarkedCoefficient
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The exact number of marked j-subsets is (j+1) times the number of
(j+1)-subsets, including empty and undersized lists. -/
theorem sum_erased_choose_marked (J : Finset ℤ) (j : ℕ) :
    (∑ a ∈ J, (((J.erase a).card.choose j:ℕ):ℝ)) =
      (j+1:ℝ) * ((J.card.choose (j+1):ℕ):ℝ) := by
  have h := marked_subset_sum_reindex J j (fun _ => (1:ℝ))
  simpa only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one] using h

/-- Summing the per-marker diagonal estimates retains the exact marked
subset coefficient and the full accumulated error. -/
theorem conditioned_marked_diagonal_all_markers
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ a ∈ J, ∀ S ∈ (J.erase a).powersetCard j,
        (∀ i, markedShift a (markedSubsetList j S) i ≠ 0) ∧
        (∀ i, |markedShift a (markedSubsetList j S) i| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4:ℕ):ℝ) → 0 < Y →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let Q := (squarefreeCorrelationModuli (N^4)).filter (fun q => q.Coprime W)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      let mult : ℝ := (j+1:ℝ)*((J.card.choose (j+1):ℕ):ℝ)
      |(∑ a ∈ J, ∑ S ∈ (J.erase a).powersetCard j,
          conditionedMarkedAllPair M N w χ G L Y P b a (S,S)) -
        mult*d^(j+1)*markedSquareCoefficient M j w χ G| ≤
        mult * (B*(∑ q ∈ Q, ((2^((1+1)+(j+j)))^q.primeFactors.card:ℕ) *
          maxReducedProgressionError P Y (q*W))/(Y/(Nat.totient W:ℝ)) + d^(j+1)*ε) := by
  classical
  obtain ⟨B,hB,hpoint⟩ := conditioned_marked_diagonal_subset_sum M j w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨B,hB,?_⟩
  intro ε hε
  filter_upwards [hpoint ε hε] with L hL
  intro J D N P Y b hD hDle hshift hN hY hp W hb hbc
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  let A : ℝ := B*(∑ q ∈ (squarefreeCorrelationModuli (N^4)).filter (fun q => q.Coprime W),
    ((2^((1+1)+(j+j)))^q.primeFactors.card:ℕ) * maxReducedProgressionError P Y (q*W)) /
      (Y/(Nat.totient W:ℝ)) + d^(j+1)*ε
  let f : ℤ → ℝ := fun a => (∑ S ∈ (J.erase a).powersetCard j,
      conditionedMarkedAllPair M N w χ G L Y P b a (S,S)) -
    (((J.erase a).card.choose j:ℕ):ℝ)*d^(j+1)*markedSquareCoefficient M j w χ G
  have hpnt : ∀ a ∈ J, |f a| ≤ (((J.erase a).card.choose j:ℕ):ℝ)*A := by
    intro a ha
    have hh := hL (J.erase a) a D N P Y b (Finset.notMem_erase _ _) hD hDle
      (hshift a ha) hN hY hp hb hbc
    exact hh
  have hsum := Finset.abs_sum_le_sum_abs (s := J) (f := f)
  have hterm := Finset.sum_le_sum hpnt
  have hcoef := sum_erased_choose_marked J j
  have hsumf : (∑ a ∈ J, f a) =
      (∑ a ∈ J, ∑ S ∈ (J.erase a).powersetCard j,
        conditionedMarkedAllPair M N w χ G L Y P b a (S,S)) -
      (j+1:ℝ)*((J.card.choose (j+1):ℕ):ℝ)*d^(j+1)*markedSquareCoefficient M j w χ G := by
    dsimp [f]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hcoef]
  rw [hsumf] at hsum
  have hres := hsum.trans hterm
  rw [← Finset.sum_mul, hcoef] at hres
  simpa only [A,d] using hres

#print axioms sum_erased_choose_marked
#print axioms conditioned_marked_diagonal_all_markers
end PrimeShifts
