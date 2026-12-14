module
public import MomentConditionedMixedDiagonal
public import MomentConditionedDiagonalBound
public import MomentMarkedSaving
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A diagonal subset in a good source class has the evaluated marked
coefficient, with its marker-density factor and explicit errors. -/
theorem conditioned_marked_diagonal_subset_point
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (a : ℤ) (S : Finset ℤ) (hs : S.card = j), a ∉ S →
      ∀ (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ i, markedShift a (S.orderEmbOfFin hs) i ≠ 0) →
      (∀ i, |markedShift a (S.orderEmbOfFin hs) i| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4:ℕ):ℝ) → 0 < Y →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let Q := (squarefreeCorrelationModuli (N^4)).filter (fun q => q.Coprime W)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |conditionedMarkedAllPair M N w χ G L Y P b a (S,S) -
        d^(j+1) * markedSquareCoefficient M j w χ G| ≤
        B*(∑ q ∈ Q, ((2^((1+1)+(j+j)))^q.primeFactors.card:ℕ) *
          maxReducedProgressionError P Y (q*W))/(Y/(Nat.totient W:ℝ)) + d^(j+1)*ε := by
  classical
  obtain ⟨B,hB,huniform⟩ := marked_pair_test_uniform_bound M j j w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨B,hB,?_⟩
  intro ε hε
  filter_upwards [conditioned_marked_diagonal_correlation M j w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro a S hs ha D N P Y b hD hDle hnz hbound hN hY hp W hb hbc
  have hf : ∀ i, S.orderEmbOfFin hs i ≠ a := by
    intro i hi
    apply ha
    rw [← hi]
    exact S.orderEmbOfFin_mem hs i
  have h := hL a (S.orderEmbOfFin hs) D (N^4) P Y B b
    (S.orderEmbOfFin hs).injective hf hD hDle hnz hbound hN hY hB
    (fun d _ => by simpa only [markedCorrelationTest,markedPairTest] using huniform L hLpos d) hp hb hbc
  dsimp only at h
  have hcard : (shiftValues (markedShift a (S.orderEmbOfFin hs))).card = j+1 := by
    unfold markedShift
    rw [marked_shiftValues_eq_insert_union a S S hs hs, Finset.union_self,
      Finset.card_insert_of_notMem ha, hs]
  rw [hcard, conditioned_scale_norm L W (j+1) hLpos, conditioned_scale_eq_real] at h
  subst j
  have heq : markedPairShift S.card S.card a (S,S) = markedShift a (S.orderEmbOfFin rfl) := by
    simp [markedPairShift,markedShift]
  simpa only [conditionedMarkedAllPair, heq, markedCorrelationTest,markedPairTest,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using h

#print axioms conditioned_marked_diagonal_subset_point
end PrimeShifts
