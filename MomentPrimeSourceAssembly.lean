module
public import MomentKernelDiagonalSum
public import MomentActualErrorSum
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def fixedDimensionWeight (j : ℕ) (L : ℝ) (S T : Finset ℤ) : ℂ := by
  classical
  exact if hs : S.card = j then if ht : T.card = j then
    let h := Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
    (L:ℂ)^(-((shiftValues h).card:ℤ)) * ∏' p : ℕ, singularPrimeFactor (j+j) h p
  else 0 else 0

noncomputable def fixedDimensionPointError (j : ℕ) (L C : ℝ) (b : ℕ)
    (A : ℝ) (S T : Finset ℤ) : ℝ := by
  classical
  exact if hs : S.card = j then if ht : T.card = j then
    let h := Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
    A + C * (Real.log L)^b * (‖(L:ℂ)^(-((shiftValues h).card:ℤ))‖ / Real.sqrt L)
  else 0 else 0

/-- The actual fixed-dimensional prime correlations sum around their diagonal
main term, with both progression and Fourier errors retained explicitly. -/
theorem fixed_dimension_prime_source_assembled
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
      ∑ S ∈ J.powerset.filter (fun S => S.card = j),
        ∑ T ∈ J.powerset.filter (fun T => T.card = j),
          fixedDimensionPointError j L C b A S T := by
  classical
  obtain ⟨W,hclass,C,b,hC,hcorr⟩ :=
    paired_correlation_with_complete_kernel_classification M j j w χ ρ r hρ hr
      hw hwcompact hχ hcut hvanish
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hcorr] with L hL
  intro J D N P Y B E hD hDexp hN hY hB hE hP hAP hshift hFbound
  dsimp only
  apply fixed_dimension_real_correlation_sum_error j J.powerset
    (fixedDimensionWeight j L)
    (fun S T => fixedDimensionCorrelation M j j w χ L N P Y (S,T))
    (fixedDimensionPointError j L C b
      (B * (∑ q ∈ squarefreeCorrelationModuli N,
        ((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) * E q) / Y)) W _ hclass
  intro S hS T hT
  obtain ⟨hSJ,hs⟩ := Finset.mem_filter.mp hS
  obtain ⟨hTJ,ht⟩ := Finset.mem_filter.mp hT
  have ⟨hnz,hbound⟩ := hshift S T hs ht (Finset.mem_powerset.mp hSJ)
    (Finset.mem_powerset.mp hTJ)
  have h := hL (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) D N P Y B E
    hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  simpa only [fixedDimensionWeight, fixedDimensionKernel, fixedDimensionCorrelation,
    fixedDimensionPointError, dite_eq_left hs, dite_eq_left ht] using h

#print axioms fixed_dimension_prime_source_assembled
end PrimeShifts
