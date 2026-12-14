module
public import MomentPrimeSourceBound
public import MomentUniformActual
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The explicit prime-source bound with the test coefficient bound discharged. -/
theorem fixed_dimension_prime_source_uniform_bound
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ C B : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → Real.exp ((ρ+ρ)*L) ≤ N →
      0 < Y → (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
        S ⊆ J → T ⊆ J →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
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
  obtain ⟨C,b,hC,hcorr⟩ :=
    fixed_dimension_prime_source_explicit_bound M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨B,hB,hcoeff⟩ :=
    canonical_paired_test_uniform_bound M j j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨C,B,b,hC,hB,?_⟩
  filter_upwards [hcorr, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro J D N P Y E hD hDexp hN hY hE hP hAP hshift
  exact hL J D N P Y B E hD hDexp hN hY hB hE hP hAP hshift
    (fun d _ => hcoeff L hLpos d)

#print axioms fixed_dimension_prime_source_uniform_bound
end PrimeShifts
