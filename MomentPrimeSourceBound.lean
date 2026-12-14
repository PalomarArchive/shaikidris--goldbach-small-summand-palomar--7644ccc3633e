module
public import MomentPrimeSourceError
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The diagonal prime-source estimate with explicit aggregate error. -/
theorem fixed_dimension_prime_source_explicit_bound
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → Real.exp ((ρ+ρ)*L) ≤ N →
      0 < Y → 0 ≤ B → (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
        S ⊆ J → T ⊆ J →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      (∀ d ∈ boundedCorrelationTuples (j+j) N,
        |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd j i)) *
         truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.natAdd j i))| ≤ B) →
      let A := B * (∑ q ∈ squarefreeCorrelationModuli N,
        ((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) * E q) / Y
      |(∑ S ∈ J.powerset.filter (fun S => S.card = j),
        ∑ T ∈ J.powerset.filter (fun T => T.card = j),
          fixedDimensionCorrelation M j j w χ L N P Y (S,T)) -
        (∑ S ∈ J.powerset.filter (fun S => S.card = j),
          (fixedDimensionWeight j L S S).re) *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)| ≤
      ((J.card : ℝ)^(j+j)) * A +
        (C * (Real.log L)^b / Real.sqrt L) *
          ∑ t ∈ Finset.range (j+j+1), ((4 * J.card : ℝ) / L)^t := by
  classical
  obtain ⟨C,b,hC,hcorr⟩ :=
    fixed_dimension_prime_source_assembled M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hcorr, eventually_ge_atTop (1:ℝ)] with L hL hLone
  intro J D N P Y B E hD hDexp hN hY hB hE hP hAP hshift hFbound
  have hsum0 : 0 ≤ ∑ q ∈ squarefreeCorrelationModuli N,
      (((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) : ℝ) * E q := by
    apply Finset.sum_nonneg
    intro q hq
    exact mul_nonneg (by positivity) (hE q)
  have hA : 0 ≤ B * (∑ q ∈ squarefreeCorrelationModuli N,
      ((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) * E q) / Y :=
    div_nonneg (mul_nonneg hB hsum0) hY.le
  exact le_trans (hL J D N P Y B E hD hDexp hN hY hB hE hP hAP hshift hFbound)
    (fixed_dimension_prime_source_error_sum J j b L C _ hLone hC hA)

#print axioms fixed_dimension_prime_source_explicit_bound
end PrimeShifts
