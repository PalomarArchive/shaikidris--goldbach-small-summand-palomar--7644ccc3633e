module
public import Goldbach.IntegerQuotientVariation
public import EulerPaperFrequency
@[expose] public section
namespace GoldbachEvenClasses
open Finset PrimeShifts

/-- The exact integer-source local quotient has uniform O(δ log p/p)
frequency variation at every prime, including exceptional residues. -/
theorem integer_local_frequency_variation (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (p : ℕ) (s : Fin m → ℂ) (δ : ℝ),
      2 ≤ (p:ℝ) → 0 ≤ δ → (∀ i, 0 ≤ (s i).re) → (∀ i, ‖s i‖ ≤ δ) →
      ‖integerSourceFactor m h p s / paperComparisonFactor m h p s -
        integerSourceFactor m h p (fun _ => 0) / paperComparisonFactor m h p (fun _ => 0)‖ ≤
        C * δ * Real.log p / p := by
  obtain ⟨C,hC,hc⟩ := integerSource_quotient_uniform_variation m
  refine ⟨2*C, by positivity, ?_⟩
  intro h p s δ hp hδ hs hnorm
  have hp0 : 0 < (p:ℝ) := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  let z : Fin m → ℂ := fun i => ((p:ℝ):ℂ)^(-s i)
  let w : Fin m → ℂ := fun _ => 1
  let T := shiftSubsetFamily (fun i => h i % (p:ℤ))
  let O := (shiftSubsetFamily h).filter (fun U => ¬Even U.card)
  let E := (shiftSubsetFamily h).filter (fun U => Even U.card)
  let ε : ℝ := 2 * Real.log p * δ
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hz : ∀ i, ‖z i‖ ≤ 1 := fun i => primePower_norm_le_one p (s i) (by linarith) (hs i)
  have hw : ∀ i, ‖w i‖ ≤ 1 := by intro i; simp [w]
  have hzw : ∀ i, ‖z i - w i‖ ≤ ε := by
    intro i
    have hh := primePower_frequency_bound p (s i) (by linarith) (hs i)
    have hcoeff : 0 ≤ 2 * Real.log p := by positivity
    exact hh.trans (mul_le_mul_of_nonneg_left (hnorm i) hcoeff)
  have hb := hc T O E z w p ε hp hε hz hw hzw
  have hsource (v : Fin m → ℂ) :
      integerSourceFamily T (fun i => ((p:ℝ):ℂ)^(-v i)) p = integerSourceFactor m h p v := by
    have hterm (U : Finset (Fin m)) :
        (∏ i ∈ U, ((p:ℝ):ℂ)^(-v i)) = ((p:ℝ):ℂ)^(-(∑ i ∈ U, v i)) :=
      primePower_prod U v p hp0
    simp only [Complex.ofReal_natCast] at hterm
    simp only [integerSourceFamily, integerSourceFactor, T, Complex.ofReal_natCast, hterm]
  have hsourcez : integerSourceFamily T z p = integerSourceFactor m h p s := hsource s
  have hsourcew : integerSourceFamily T w p = integerSourceFactor m h p (fun _ => 0) := by
    simpa [w] using hsource (fun _ => 0)
  have hcompz : localComparison O E (fun U => ∏ i ∈ U, z i) p =
      paperComparisonFactor m h p s := localComparison_as_paper_product h s p hp0
  have hcompw : localComparison O E (fun U => ∏ i ∈ U, w i) p =
      paperComparisonFactor m h p (fun _ => 0) := by
    have hh := localComparison_as_paper_product h (fun _ => 0) p hp0
    simpa [w, O, E, paperComparisonFactor] using hh
  rw [hsourcez, hsourcew, hcompz, hcompw] at hb
  convert hb using 1
  dsimp [ε]
  ring

#print axioms integer_local_frequency_variation
end GoldbachEvenClasses
