module
public import MomentSecondMomentA3
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The class coefficient is bounded by the factorial majorant in (A.2). -/
theorem moment_class_coefficient_size_bound (J : Finset ℤ) (K j : ℕ)
    (L C : ℝ) (hL : 0 < L)
    (hsize : (J.card : ℝ) *
      ((∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C) :
    0 ≤ momentClassCoefficient J K j L ∧
      momentClassCoefficient J K j L ≤ C^j / (Nat.factorial j:ℝ) := by
  classical
  let W := ∏ p ∈ primeCutoff K, p
  let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
  have hW : 0 < W := by
    dsimp [W]
    apply Finset.prod_pos
    intro p hp
    exact ((Finset.mem_filter.mp hp).2 : p.Prime).pos
  have hd : 0 ≤ d := by
    dsimp [d]
    apply Finset.prod_nonneg
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp'.one_le
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp1)
  have hb : 0 ≤ d/L := div_nonneg hd hL.le
  have hcoeff := (reduced_class_coefficients_bounds J W (d/L) hW hb).2.2 j
  change 0 ≤ reducedClassCoefficient J W j (d/L) ∧
    reducedClassCoefficient J W j (d/L) ≤ _
  refine ⟨hcoeff.1, hcoeff.2.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) hb) hsize j

#print axioms moment_class_coefficient_size_bound

theorem normalized_second_moment_under_class_size_bound
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ A C : ℝ)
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
    (haverage : ∀ᶠ L : ℝ in atTop, ∃ D : ℤ,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D ∧ (∀ a ∈ J L, |a| ≤ D) ∧
      3 ≤ K L ∧ Real.log (2*(D:ℝ)) ≤ A*(K L) ∧ 0 < L ∧
      ((J L).card : ℝ) *
        ((∏ p ∈ primeCutoff (K L), (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L -
      ∑ j ∈ Finset.range (M+1), momentClassCoefficient (J L) (K L) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)) atTop (𝓝 0) := by
  apply normalized_second_moment_with_class_coefficients M w χ ρ r C₀ A
    hρ hr hC₀ hA hw hwcompact hχ hcut hvanish J N P Y K hK hbase hinputs
  intro j hj
  refine ⟨C^j / (Nat.factorial j:ℝ), ?_⟩
  filter_upwards [haverage] with L hL
  obtain ⟨D,hnz,hD,hbound,hKL,hscale,hLpos,hsize⟩ := hL
  refine ⟨D,hnz,hD,hbound,hKL,hscale,hLpos,?_⟩
  exact (moment_class_coefficient_size_bound (J L) (K L) j L C hLpos hsize).2

#print axioms normalized_second_moment_under_class_size_bound
end PrimeShifts
