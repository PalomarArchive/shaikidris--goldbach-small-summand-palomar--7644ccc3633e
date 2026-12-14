module
public import MomentKernelDecomposition
public import MomentGivenWeightAssembly
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

theorem appendedShiftBlock_card_le_two_light {j k : ℕ} (h : Fin j → ℤ) (g : Fin k → ℤ)
    (hh : Function.Injective h) (hg : Function.Injective g) (a : ℤ) :
    (coordinateShiftBlock (Fin.append h g) a).card ≤ 2 := by
  classical
  by_contra hn
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < (coordinateShiftBlock (Fin.append h g) a).card by omega)
  simp only [coordinateShiftBlock, mem_filter, mem_univ, true_and] at hx hy hz
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      simp only [Fin.append_left] at hx hy
      exact hxy (congrArg (Fin.castAdd k) (hh (hx.trans hy.symm)))
    | right y =>
      induction z using Fin.addCases with
      | left z =>
        simp only [Fin.append_left] at hx hz
        exact hxz (congrArg (Fin.castAdd k) (hh (hx.trans hz.symm)))
      | right z =>
        simp only [Fin.append_right] at hy hz
        exact hyz (congrArg (Fin.natAdd j) (hg (hy.trans hz.symm)))
  | right x =>
    induction y using Fin.addCases with
    | right y =>
      simp only [Fin.append_right] at hx hy
      exact hxy (congrArg (Fin.natAdd j) (hg (hx.trans hy.symm)))
    | left y =>
      induction z using Fin.addCases with
      | right z =>
        simp only [Fin.append_right] at hx hz
        exact hxz (congrArg (Fin.natAdd j) (hg (hx.trans hz.symm)))
      | left z =>
        simp only [Fin.append_left] at hy hz
        exact hyz (congrArg (Fin.castAdd k) (hh (hy.trans hz.symm)))


/-- The actual appended shift pattern has zero kernel coefficient when a
left-side coordinate occurs on no right-side shift. -/
theorem appended_kernel_left_singleton_zero {j k : ℕ}
    (W : 𝓢((Fin (j+k) → ℝ), ℂ)) (h : Fin j → ℤ) (g : Fin k → ℤ)
    (hh : Function.Injective h) (hg : Function.Injective g) (i : Fin j)
    (hn : ∀ q, g q ≠ h i)
    (hzero : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → v (Fin.castAdd k i) = 0 →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.castAdd k i) : ℂ))) = 0) :
    (∫ y, W y * repeatedCoordinateKernel (Fin.append h g) y) = 0 := by
  apply repeated_kernel_singleton_zero W (Fin.append h g) (Fin.castAdd k i)
    (append_left_unique h g hh i hn)
  · exact appendedShiftBlock_card_le_two_light h g hh hg
  · exact hzero

/-- Symmetric right-side result. -/
theorem appended_kernel_right_singleton_zero {j k : ℕ}
    (W : 𝓢((Fin (j+k) → ℝ), ℂ)) (h : Fin j → ℤ) (g : Fin k → ℤ)
    (hh : Function.Injective h) (hg : Function.Injective g) (i : Fin k)
    (hn : ∀ q, h q ≠ g i)
    (hzero : ∀ v : Fin (j+k) → ℝ, (∀ q, 0 ≤ v q) → v (Fin.natAdd j i) = 0 →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.natAdd j i) : ℂ))) = 0) :
    (∫ y, W y * repeatedCoordinateKernel (Fin.append h g) y) = 0 := by
  apply repeated_kernel_singleton_zero W (Fin.append h g) (Fin.natAdd j i)
    (append_right_unique h g hg i hn)
  · exact appendedShiftBlock_card_le_two_light h g hh hg
  · exact hzero


theorem paired_correlation_with_offdiagonal_kernel_zero
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ W : 𝓢((Fin (j+k) → ℝ), ℂ),
      (∀ (h : Fin j → ℤ) (g : Fin k → ℤ), Function.Injective h → Function.Injective g →
        ∀ (i : Fin j), (∀ q, g q ≠ h i) →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append h g) y) = 0) ∧
      (∀ (h : Fin j → ℤ) (g : Fin k → ℤ), Function.Injective h → Function.Injective g →
        ∀ (i : Fin k), (∀ q, h q ≠ g i) →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append h g) y) = 0) ∧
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
    paired_simplex_prime_correlation_with_faces M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨W,?_,?_,C,b,hC,hcorr⟩
  · intro h g hh hg i hn
    exact appended_kernel_left_singleton_zero W h g hh hg i hn (fun v hv hi => hl v i hv hi)
  · intro h g hh hg i hn
    exact appended_kernel_right_singleton_zero W h g hh hg i hn (fun v hv hi => hright v i hv hi)

#print axioms paired_correlation_with_offdiagonal_kernel_zero

#print axioms appended_kernel_left_singleton_zero
#print axioms appended_kernel_right_singleton_zero
end PrimeShifts
