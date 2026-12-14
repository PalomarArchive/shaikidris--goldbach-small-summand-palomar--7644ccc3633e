module
public import MomentConditionedSubset
public import MomentUniformActual
public import MomentUnionScale
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The scale in the conditioned correlation is the real class-density
parameter raised to the number of distinct shifts. -/
theorem conditioned_scale_norm (L : ℝ) (W t : ℕ) (hL : 0 < L) :
    ‖(L:ℂ)^(-(t:ℤ)) * ((W:ℂ)/(Nat.totient W:ℂ))^t‖ =
      (((W:ℝ)/(Nat.totient W:ℝ))/L)^t := by
  have hn : ‖(W:ℂ)/(Nat.totient W:ℂ)‖ = (W:ℝ)/(Nat.totient W:ℝ) := by
    simp
  rw [norm_mul, norm_zpow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL, hn, zpow_neg, zpow_natCast, div_pow]
  ring

/-- Actual normalized class-conditioned correlation, extended by zero
outside the specified subset dimensions. -/
noncomputable def conditionedFixedCorrelation (M j k : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ)
    (S T : Finset ℤ) : ℝ := by
  classical
  exact if hs : S.card = j then if ht : T.card = k then
    let W := primorial (smallRadiusCutoff L)
    divisorCorrelation (P.filter (fun p => p % W = b))
      ((boundedCorrelationTuples (j+k) N).filter (fun d => ∀ i, (d i).Coprime W))
      (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))
      (fun d => truncatedCumulativeSimplexTest M w χ L j (fun i => d (Fin.castAdd k i)) *
        truncatedCumulativeSimplexTest M w χ L k (fun i => d (Fin.natAdd j i))) /
      (Y / (Nat.totient W:ℝ))
  else 0 else 0

/-- Unequal actual subsets have only progression error and a relative
Fourier error scaled by the union size. -/
theorem conditioned_unequal_subset_point_bound
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ≠ T →
      ∀ (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) →
      (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      |conditionedFixedCorrelation M j k w χ L N P Y b S T| ≤
        H * (∑ q ∈ Q, ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ)) +
        (((W:ℝ)/(Nat.totient W:ℝ))/L)^((S ∪ T).card) * ε := by
  classical
  obtain ⟨Z,hzero,hcorr⟩ := paired_conditioned_correlation_with_subset_cancellation
    M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨H,hH,huniform⟩ := canonical_paired_test_uniform_bound
    M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨H,hH,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro S T hs ht hne D N P Y b hD hDle hnz hbound hN hY hp W hb hbc
  have h := hL (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) D N P Y H b
    hD hDle hnz hbound hN hY hH (fun d _ => huniform L hLpos d) hp hb hbc
  dsimp only at h
  rw [hzero S T hs ht hne, mul_zero, Complex.zero_re, sub_zero] at h
  rw [paired_shiftValues_eq_union S T hs ht, conditioned_scale_norm L W _ hLpos] at h
  simpa only [conditionedFixedCorrelation, dite_eq_left hs, dite_eq_left ht] using h

#print axioms conditioned_scale_norm
#print axioms conditioned_unequal_subset_point_bound
end PrimeShifts
