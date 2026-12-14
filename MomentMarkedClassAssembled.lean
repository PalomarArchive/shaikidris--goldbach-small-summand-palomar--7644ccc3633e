module
public import MomentMarkedTotalAssembled
public import MomentSecondMomentA3
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The marked diagonal coefficient tends to the reduced-class coefficient
when the prime cutoff diverges and the coefficients stay bounded. -/
theorem marked_diagonal_coefficient_tendsto
    (M j : ℕ) (w χ G : ℝ → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (J : ℝ → Finset ℤ) (K : ℝ → ℕ)
    (hK : Tendsto K atTop atTop)
    (hdata : ∀ᶠ L : ℝ in atTop, ∃ D : ℤ,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D ∧ (∀ a ∈ J L, |a| ≤ D) ∧
      3 ≤ K L ∧ Real.log (2*(D:ℝ)) ≤ A*(K L) ∧ 0 < L ∧
      momentClassCoefficient (J L) (K L) (j+1) L ≤ B) :
    Tendsto (fun L : ℝ =>
      ((j+1 : ℝ) * ∑ T ∈ (J L).powersetCard (j+1),
        (markedSetWeight L T * (markedSquareCoefficient M j w χ G : ℂ)).re) -
      (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient (J L) (K L) (j+1) L) atTop (𝓝 0) := by
  obtain ⟨C,hC,hest⟩ := marked_diagonal_main_average_uniform M j w χ G A hA
  have hKreal : Tendsto (fun L : ℝ => ((K L : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK
  have hlog : Tendsto (fun L : ℝ => Real.log ((K L : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hKreal
  have hmajor : Tendsto (fun L : ℝ => (j+1 : ℝ) * |markedSquareCoefficient M j w χ G| *
      ((C / Real.log (K L)) * B)) atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hlog
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hinv).mul tendsto_const_nhds))
  apply squeeze_zero_norm' _ hmajor
  filter_upwards [hdata] with L hL
  obtain ⟨D,hnz,hD,hbound,hKL,hscale,hLpos,hcoef⟩ := hL
  have hlognonneg : 0 ≤ Real.log (K L) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K L by omega))
  have ht := hest (J L) D (K L) L hnz hD hbound hKL hscale hLpos
  change |(∑ a ∈ J L, markedMomentDimensionMain M j w χ G (J L) a L) -
    (j+1 : ℝ) * markedSquareCoefficient M j w χ G * momentClassCoefficient (J L) (K L) (j+1) L| ≤
      (j+1 : ℝ) * |markedSquareCoefficient M j w χ G| *
        ((C / Real.log (K L)) * momentClassCoefficient (J L) (K L) (j+1) L) at ht
  rw [marked_diagonal_main_sum_reindex] at ht
  have hfactor : 0 ≤ (j+1 : ℝ) * |markedSquareCoefficient M j w χ G| * (C / Real.log (K L)) := by positivity
  have hbound' := mul_le_mul_of_nonneg_left hcoef hfactor
  simpa only [Real.norm_eq_abs] using ht.trans (by convert hbound' using 1 <;> ring)

/-- Conditional asymptotic for the marked majorant underlying the second
line of (A.6), for the truncated product-form test and explicit uniform inputs. -/
theorem marked_total_moment_with_class_coefficients
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ Ksize A₀ : ℝ) (hC₀ : 0 ≤ C₀) (hKsize : 0 ≤ Ksize) (hA₀ : 0 ≤ A₀)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ) (target : ℝ → ℤ → ℕ → ℕ)
    (K : ℝ → ℕ) (hK : Tendsto K atTop atTop)
    (hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, (∀ n ∈ P L, (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ P L, target L a n ≠ 0)))
    (hsize : ∀ᶠ L : ℝ in atTop, ((J L).card : ℝ) ≤ Ksize*L)
    (hoff : ∀ j ≤ M, ∀ k ≤ M, markedTotalOffConditions j k ρ C₀ J D N P Y A z E R)
    (hdiag : ∀ j ≤ M, markedTotalDiagConditions j ρ C₀ J D N P Y A z E R)
    (haverage : ∀ j ≤ M, ∃ B : ℝ, ∀ᶠ L : ℝ in atTop, ∃ D' : ℤ,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D' ∧ (∀ a ∈ J L, |a| ≤ D') ∧
      3 ≤ K L ∧ Real.log (2*(D':ℝ)) ≤ A₀*(K L) ∧ 0 < L ∧
      momentClassCoefficient (J L) (K L) (j+1) L ≤ B) :
    Tendsto (fun L : ℝ =>
      (∑ a ∈ J L, (∑ n ∈ P L, Real.log n * ((fullPrimeMarker (target L a n) L G)^2 *
        (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L) -
      ∑ j ∈ Finset.range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient (J L) (K L) (j+1) L) atTop (𝓝 0) := by
  have hmoment := marked_total_moment_of_uniform_conditions M w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
    C₀ Ksize hC₀ hKsize J D N P Y A z E R target hbase hsize hoff hdiag
  have hparts : ∀ j ∈ Finset.range (M+1), Tendsto (fun L : ℝ =>
      ((j+1 : ℝ) * ∑ T ∈ (J L).powersetCard (j+1),
        (markedSetWeight L T * (markedSquareCoefficient M j w χ G : ℂ)).re) -
      (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient (J L) (K L) (j+1) L) atTop (𝓝 0) := by
    intro j hj
    obtain ⟨B,hdata⟩ := haverage j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact marked_diagonal_coefficient_tendsto M j w χ G A₀ B hA₀ J K hK hdata
  have hsum := tendsto_finsetSum (Finset.range (M+1)) (fun j hj => hparts j hj)
  have htotal := hmoment.add hsum
  simp only [Finset.sum_const_zero, add_zero] at htotal
  convert htotal using 1
  funext L
  simp only [Finset.sum_sub_distrib]
  ring

#print axioms marked_total_moment_with_class_coefficients
#print axioms marked_diagonal_coefficient_tendsto
end PrimeShifts
