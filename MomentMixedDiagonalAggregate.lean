module
public import MomentMixedDiagonalCorrelation
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset Filter
open scoped Topology ContDiff SchwartzMap

noncomputable def markedShift {j : ℕ} (a : ℤ) (f : Fin j → ℤ) : Fin ((1+1)+(j+j)) → ℤ :=
  Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)

noncomputable def markedCorrelationTest (M j : ℕ) (w χ G : ℝ → ℝ) (L : ℝ) :
    (Fin ((1+1)+(j+j)) → ℕ) → ℝ :=
  correlationPairTest
    (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
    (correlationPairTest
      (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
      (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1)))

noncomputable def markedSquareCoefficient (M j : ℕ) (w χ G : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ in Set.Ioi (0:ℝ), (deriv G x)^2) *
    (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
      (lightTruncatedSimplexIntegrand M j w χ u +
        ∫ x in Set.Ici (0:ℝ), lightTruncatedSimplexIntegrand M (j+1) w χ (Fin.snoc u x))^2)

noncomputable def markedScale {j : ℕ} (L : ℝ) (a : ℤ) (f : Fin j → ℤ) : ℂ :=
  (L:ℂ)^(-((shiftValues (markedShift a f)).card:ℤ))

noncomputable def markedSingular {j : ℕ} (a : ℤ) (f : Fin j → ℤ) : ℂ :=
  ∏' p : ℕ, singularPrimeFactor ((1+1)+(j+j)) (markedShift a f) p

/-- Actual diagonal correlations over any finite family of injective shift
lists have the sum of their evaluated main terms, with all errors retained. -/
theorem mixed_diagonal_correlation_family_sum {ι : Type*} [DecidableEq ι]
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (A : Finset ι) (a : ℤ) (fs : ι → Fin j → ℤ)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      (∀ i ∈ A, Function.Injective (fs i) ∧ (∀ t, fs i t ≠ a)) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ i ∈ A, (∀ t, markedShift a (fs i) t ≠ 0) ∧ (∀ t, |markedShift a (fs i) t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+j)) N, |markedCorrelationTest M j w χ G L d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |(∑ i ∈ A, divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+j)) N)
          (markedShift a (fs i)) (markedCorrelationTest M j w χ G L) / Y) -
        (∑ i ∈ A, ((markedScale L a (fs i) * markedSingular a (fs i)) * (markedSquareCoefficient M j w χ G : ℂ)).re)| ≤
      ∑ i ∈ A, (B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ ((1+1)+(j+j))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖markedScale L a (fs i)‖ / Real.sqrt L)) := by
  obtain ⟨C,b,hC,hpoint⟩ := mixed_diagonal_correlation_square M j w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hpoint] with L hL
  intro A a fs D N P Y B E hfamily hD hDexp hshifts hN hY hB hbound hE hP hAP
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ A, |divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+j)) N)
          (markedShift a (fs i)) (markedCorrelationTest M j w χ G L) / Y -
          ((markedScale L a (fs i) * markedSingular a (fs i)) * (markedSquareCoefficient M j w χ G : ℂ)).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hinj,ha⟩ := hfamily i hi
      obtain ⟨hnz,hsize⟩ := hshifts i hi
      have hh := hL a (fs i) D N P Y B E hinj ha hD hDexp hnz hsize hN hY hB hbound hE hP hAP
      simpa only [markedShift,markedCorrelationTest,markedScale,markedSingular,markedSquareCoefficient] using hh

/-- Enumerate a subset of the selected dimension; off-dimension values are
irrelevant because sums use `powersetCard`. -/
noncomputable def markedSubsetList (j : ℕ) (S : Finset ℤ) : Fin j → ℤ := by
  classical
  exact if h : S.card = j then S.orderEmbOfFin h else fun _ => 0

/-- The finite-family aggregate applies directly to the size-j subsets of a
reduced list, with one diagonal correlation for each subset. -/
theorem mixed_diagonal_subset_sum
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
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+j)) N, |markedCorrelationTest M j w χ G L d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |(∑ S ∈ J.powersetCard j, divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+j)) N)
          (markedShift a (markedSubsetList j S)) (markedCorrelationTest M j w χ G L) / Y) -
        (∑ S ∈ J.powersetCard j, ((markedScale L a (markedSubsetList j S) * markedSingular a (markedSubsetList j S)) * (markedSquareCoefficient M j w χ G : ℂ)).re)| ≤
      ∑ S ∈ J.powersetCard j, (B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ ((1+1)+(j+j))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖markedScale L a (markedSubsetList j S)‖ / Real.sqrt L)) := by
  classical
  obtain ⟨C,b,hC,hfam⟩ := mixed_diagonal_correlation_family_sum
    (ι := Finset ℤ) M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hfam] with L hL
  intro J a D N P Y B E ha hD hDexp hshifts hN hY hB hbound hE hP hAP
  apply hL (J.powersetCard j) a (markedSubsetList j) D N P Y B E ?_ hD hDexp hshifts hN hY hB hbound hE hP hAP
  intro S hS
  obtain ⟨hSJ,hs⟩ := Finset.mem_powersetCard.mp hS
  have he : markedSubsetList j S = S.orderEmbOfFin hs := by
    simp [markedSubsetList,hs]
  rw [he]
  refine ⟨(S.orderEmbOfFin hs).injective,?_⟩
  intro i hi
  apply ha
  apply hSJ
  rw [← hi]
  exact S.orderEmbOfFin_mem hs i

#print axioms mixed_diagonal_subset_sum
#print axioms mixed_diagonal_correlation_family_sum
end PrimeShifts
