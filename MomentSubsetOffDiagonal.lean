module
public import MomentActualOffDiagonal
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- Unequal ordered subsets have no kernel main term, using their actual
enumerations and one common weight with both face cancellations. -/
theorem ordered_subsets_kernel_zero {j k : ℕ} (W : 𝓢((Fin (j+k) → ℝ), ℂ))
    (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k) (hne : S ≠ T)
    (hl : ∀ (v : Fin (j+k) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0)
    (hr : ∀ (v : Fin (j+k) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) :
    (∫ y, W y * repeatedCoordinateKernel
      (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) = 0 := by
  classical
  by_cases hsub : S ⊆ T
  · have hnot : ¬ T ⊆ S := fun h => hne (Finset.Subset.antisymm hsub h)
    obtain ⟨a,haS,haT⟩ := Finset.not_subset.mp hnot
    have hrange : a ∈ Set.range (T.orderEmbOfFin ht) := by
      rw [Finset.range_orderEmbOfFin]
      exact haS
    obtain ⟨i,hi⟩ := hrange
    apply appended_kernel_right_singleton_zero W (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
      (S.orderEmbOfFin hs).injective (T.orderEmbOfFin ht).injective i
    · intro q heq
      apply haT
      rw [← hi, ← heq]
      exact S.orderEmbOfFin_mem hs q
    · exact fun v hv hvi => hr v i hv hvi
  · obtain ⟨a,haS,haT⟩ := Finset.not_subset.mp hsub
    have hrange : a ∈ Set.range (S.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]
      exact haS
    obtain ⟨i,hi⟩ := hrange
    apply appended_kernel_left_singleton_zero W (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
      (S.orderEmbOfFin hs).injective (T.orderEmbOfFin ht).injective i
    · intro q heq
      apply haT
      rw [← hi, ← heq]
      exact T.orderEmbOfFin_mem ht q
    · exact fun v hv hvi => hl v i hv hvi

/-- The same-weight correlation result implies cancellation for every
unequal pair of actual ordered subsets. -/
theorem ordered_subsets_kernel_zero_from_properties {j k : ℕ}
    (W : 𝓢((Fin (j+k) → ℝ), ℂ))
    (hl : ∀ (h : Fin j → ℤ) (g : Fin k → ℤ), Function.Injective h → Function.Injective g →
      ∀ (i : Fin j), (∀ q, g q ≠ h i) →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append h g) y) = 0)
    (hr : ∀ (h : Fin j → ℤ) (g : Fin k → ℤ), Function.Injective h → Function.Injective g →
      ∀ (i : Fin k), (∀ q, h q ≠ g i) →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append h g) y) = 0)
    (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k) (hne : S ≠ T) :
    (∫ y, W y * repeatedCoordinateKernel
      (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) = 0 := by
  classical
  by_cases hsub : S ⊆ T
  · have hnot : ¬ T ⊆ S := fun h => hne (Finset.Subset.antisymm hsub h)
    obtain ⟨a,haT,haS⟩ := Finset.not_subset.mp hnot
    have hrange : a ∈ Set.range (T.orderEmbOfFin ht) := by
      rw [Finset.range_orderEmbOfFin]
      exact haT
    obtain ⟨i,hi⟩ := hrange
    apply hr (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
      (S.orderEmbOfFin hs).injective (T.orderEmbOfFin ht).injective i
    intro q heq
    apply haS
    rw [← hi, ← heq]
    exact S.orderEmbOfFin_mem hs q
  · obtain ⟨a,haS,haT⟩ := Finset.not_subset.mp hsub
    have hrange : a ∈ Set.range (S.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]
      exact haS
    obtain ⟨i,hi⟩ := hrange
    apply hl (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
      (S.orderEmbOfFin hs).injective (T.orderEmbOfFin ht).injective i
    intro q heq
    apply haT
    rw [← hi, ← heq]
    exact T.orderEmbOfFin_mem ht q


theorem paired_correlation_with_unequal_subset_kernel_zero
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ),
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ≠ T →
        (∫ y, W y * repeatedCoordinateKernel
          (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) = 0) ∧
      ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin (j+k) → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples (j+k) N,
        |truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
         truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor (j+k) h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples (j+k) N) h
        (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
          truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))) / Y - main.re| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨W,hl,hright,C,b,hC,hcorr⟩ :=
    paired_correlation_with_offdiagonal_kernel_zero M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨W,?_,C,b,hC,hcorr⟩
  intro S T hs ht hne
  exact ordered_subsets_kernel_zero_from_properties W hl hright S T hs ht hne

#print axioms paired_correlation_with_unequal_subset_kernel_zero

#print axioms ordered_subsets_kernel_zero_from_properties

#print axioms ordered_subsets_kernel_zero
end PrimeShifts
