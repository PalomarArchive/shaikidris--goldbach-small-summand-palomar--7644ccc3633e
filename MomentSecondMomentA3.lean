module
public import MomentDiagonalAverage
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def momentClassCoefficient (J : Finset ℤ) (K j : ℕ) (L : ℝ) : ℝ :=
  let W := ∏ p ∈ primeCutoff K, p
  let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
  reducedClassCoefficient J W j (d/L)

/-- The A.3 diagonal coefficient error vanishes when the prime cutoff tends
to infinity and the reduced-class coefficient stays bounded. -/
theorem moment_diagonal_coefficient_tendsto
    (j : ℕ) (A B : ℝ) (hA : 0 ≤ A)
    (J : ℝ → Finset ℤ) (K : ℝ → ℕ)
    (hK : Tendsto K atTop atTop)
    (hdata : ∀ᶠ L : ℝ in atTop, ∃ D : ℤ,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D ∧ (∀ a ∈ J L, |a| ≤ D) ∧
      3 ≤ K L ∧ Real.log (2*(D:ℝ)) ≤ A*(K L) ∧ 0 < L ∧
      momentClassCoefficient (J L) (K L) j L ≤ B) :
    Tendsto (fun L : ℝ =>
      (∑ S ∈ (J L).powerset.filter (fun S => S.card = j),
        (fixedDimensionWeight j L S S).re) - momentClassCoefficient (J L) (K L) j L)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hest⟩ := moment_diagonal_coefficient_average_uniform j A hA
  have hKreal : Tendsto (fun L : ℝ => ((K L : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK
  have hlog : Tendsto (fun L : ℝ => Real.log ((K L : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hKreal
  have hmajor : Tendsto (fun L : ℝ => (C / Real.log (K L)) * B) atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hlog
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hinv).mul tendsto_const_nhds
  apply squeeze_zero_norm' _ hmajor
  filter_upwards [hdata] with L hL
  obtain ⟨D,hnz,hD,hbound,hKL,hscale,hLpos,hcoef⟩ := hL
  have hlognonneg : 0 ≤ Real.log (K L) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K L by omega))
  have ht := hest (J L) D (K L) L hnz hD hbound hKL hscale hLpos
  change |(∑ S ∈ (J L).powerset.filter (fun S => S.card = j),
    (fixedDimensionWeight j L S S).re) - momentClassCoefficient (J L) (K L) j L| ≤
      (C / Real.log (K L)) * momentClassCoefficient (J L) (K L) j L at ht
  simpa only [Real.norm_eq_abs] using ht.trans
    (mul_le_mul_of_nonneg_left hcoef (div_nonneg hC hlognonneg))

/-- Conditional first line of (A.6), for the supplied truncated simplex
family, with the manuscript's reduced-class coefficients. -/
theorem normalized_second_moment_with_class_coefficients
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ A : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (K : ℝ → ℕ)
    (hK : Tendsto K atTop atTop)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hinputs : ∀ j ≤ M, ∀ k ≤ M, ∀ᶠ L : ℝ in atTop,
      ∃ (D : ℤ) (A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
        MomentEnvelopeInput j k ρ C₀ L (J L) D (N L) (P L) (Y L) A z E R)
    (haverage : ∀ j ≤ M, ∃ B : ℝ, ∀ᶠ L : ℝ in atTop, ∃ D : ℤ,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D ∧ (∀ a ∈ J L, |a| ≤ D) ∧
      3 ≤ K L ∧ Real.log (2*(D:ℝ)) ≤ A*(K L) ∧ 0 < L ∧
      momentClassCoefficient (J L) (K L) j L ≤ B) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L -
      ∑ j ∈ Finset.range (M+1), momentClassCoefficient (J L) (K L) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)) atTop (𝓝 0) := by
  have hmoment := normalized_second_moment_under_progression_inputs M w χ ρ r C₀
    hρ hr hC₀ hw hwcompact hχ hcut hvanish J N P Y hbase hinputs
  have hparts : ∀ j ∈ Finset.range (M+1), Tendsto (fun L : ℝ =>
      momentDimensionMain M j w χ (J L) L - momentClassCoefficient (J L) (K L) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)) atTop (𝓝 0) := by
    intro j hj
    have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨B,hdata⟩ := haverage j hjM
    have hcoef := moment_diagonal_coefficient_tendsto j A B hA J K hK hdata
    have hm := hcoef.mul_const
      (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
        (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)
    simpa only [momentDimensionMain, sub_mul, zero_mul] using hm
  have hsum := tendsto_finsetSum (Finset.range (M+1)) (fun j hj => hparts j hj)
  have htotal := hmoment.add hsum
  simp only [Finset.sum_const_zero, add_zero] at htotal
  convert htotal using 1
  funext L
  simp only [Finset.sum_sub_distrib]
  ring

#print axioms moment_diagonal_coefficient_tendsto
#print axioms normalized_second_moment_with_class_coefficients
end PrimeShifts
