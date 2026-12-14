module
public import Goldbach.FourBlockUniform
public import Goldbach.IntegerPairedCorrelation
public import CorrelationKernelUniform
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- Normalized integer-source four-block correlation on a residue class. -/
noncomputable def integerFourBlock (M j k l m : ℕ) (w χ : ℝ → ℝ)
    (σ θ L : ℝ) (b : ℕ) (h : Fin ((j+k)+(l+m)) → ℤ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
    (fun n => n % W = b)
  integerDivisorCorrelation P
    ((boundedCorrelationTuples ((j+k)+(l+m)) ⌈Real.exp (σ*L)⌉₊).filter
      (fun d => ∀ i, (d i).Coprime W)) h
    (correlationPairTest
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L j)
        (truncatedCumulativeSimplexTest M w χ L k))
      (correlationPairTest (truncatedCumulativeSimplexTest M w χ L l)
        (truncatedCumulativeSimplexTest M w χ L m))) / (P.card:ℝ)

/-- Every admissible four-block term is uniformly bounded by a fixed
constant times its distinct-shift primorial scale. -/
theorem integer_four_block_uniform_scale_bound (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (b : ℕ) (h : Fin ((j+k)+(l+m)) → ℤ) (D : ℤ),
      b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (D : ℝ) ≤ L^4 →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      |integerFourBlock M j k l m w χ σ θ L b h| ≤
        C * ‖(L:ℂ)^(-((shiftValues h).card:ℤ)) *
          ((primorial (smallRadiusCutoff L):ℂ) /
            (Nat.totient (primorial (smallRadiusCutoff L)):ℂ)) ^ (shiftValues h).card‖ := by
  classical
  obtain ⟨A,hcount⟩ := four_block_integer_count_uniform σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k l m w χ ρ hρ hw hwc hχ hcut hbudget
  obtain ⟨B,hB,hint⟩ := repeatedCoordinateKernel_uniform_integral_bound volume A
  refine ⟨B+1,by linarith,?_⟩
  filter_upwards [hcount 1 (by norm_num)] with L hL
  intro b h D hb hD hDexp hDpow hnz hbound
  have hc := hL b h D hb hD hDexp hDpow hnz hbound
  let z : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ)) *
    ((primorial (smallRadiusCutoff L):ℂ) /
      (Nat.totient (primorial (smallRadiusCutoff L)):ℂ)) ^ (shiftValues h).card
  let main : ℂ := z * ∫ y, A y * repeatedCoordinateKernel h y
  have hm : |main.re| ≤ ‖z‖ * B := by
    calc
      _ ≤ ‖main‖ := Complex.abs_re_le_norm main
      _ = ‖z‖ * ‖∫ y, A y * repeatedCoordinateKernel h y‖ := by simp [main,norm_mul]
      _ ≤ ‖z‖ * B := mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (hint h)) (norm_nonneg _)
  have hc' : |integerFourBlock M j k l m w χ σ θ L b h - main.re| ≤ ‖z‖ := by
    simpa only [integerFourBlock,integerDivisorCorrelation,z,main,mul_one] using hc
  have ht : |integerFourBlock M j k l m w χ σ θ L b h| ≤
      |integerFourBlock M j k l m w χ σ θ L b h - main.re| + |main.re| := by
    have hh := abs_add_le (integerFourBlock M j k l m w χ σ θ L b h - main.re) main.re
    simpa using hh
  dsimp [z] at *
  nlinarith [norm_nonneg ((L:ℂ)^(-((shiftValues h).card:ℤ)) *
    ((primorial (smallRadiusCutoff L):ℂ) /
      (Nat.totient (primorial (smallRadiusCutoff L)):ℂ)) ^ (shiftValues h).card)]

#print axioms integer_four_block_uniform_scale_bound
end GoldbachEvenClasses
