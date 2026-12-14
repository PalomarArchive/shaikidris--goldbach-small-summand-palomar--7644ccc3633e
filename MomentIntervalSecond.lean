module
public import MomentProgressionInput
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Geometric and interval conditions for the large-radius moment. -/
structure MomentIntervalInput (ρ C₀ B L : ℝ) (J : Finset ℤ) (D : ℤ)
    (N X Y : ℕ) (P : Finset ℕ) (z : ℝ) : Prop where
  radius : L^2 ≤ (D:ℝ)
  listSize : (J.card : ℝ) ≤ C₀*L
  budget : (J.card : ℝ) ≤ B*L / Real.log (Real.log ((D:ℝ)/L))
  scale : L ≤ z
  shiftPositive : 1 ≤ D
  shiftUpper : (D:ℝ) ≤ Real.exp L
  shiftNonzero : ∀ a ∈ J, a ≠ 0
  shiftBound : ∀ a ∈ J, |a| ≤ D
  cutoff : Real.exp ((ρ+ρ)*L) ≤ N*N
  cutoffLarge : 2 ≤ N*N
  logLarge : 1 ≤ Real.log (N*N)
  zLarge : 1 ≤ z
  logBound : Real.log (N*N) ≤ z
  intervalLog : Real.log (X+Y) ≤ z
  cutoffInInterval : N*N ≤ Y
  primes : ∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y ∧ N*N < p

/-- Pairwise ordered shifts inherit nonzeroness and bounds from their list. -/
theorem appended_subset_shifts_bounded {j k : ℕ} (J S T : Finset ℤ) (D : ℤ)
    (hs : S.card = j) (ht : T.card = k) (hS : S ⊆ J) (hT : T ⊆ J)
    (hnz : ∀ a ∈ J, a ≠ 0) (hbound : ∀ a ∈ J, |a| ≤ D) :
    (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
    (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D) := by
  have hmem : ∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ∈ J := by
    intro i
    have hi : (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ∈
        shiftValues (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) := by
      simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i,rfl⟩
    rw [paired_shiftValues_eq_union S T hs ht] at hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hS hi
    · exact hT hi
  exact ⟨fun i => hnz _ (hmem i), fun i => hbound _ (hmem i)⟩

/-- The large-radius second moment follows from the unweighted discrepancy
saving for the actual interval, together with the displayed input conditions. -/
theorem radius_second_moment_of_unweighted_interval_saving
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ B : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (N X Y : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (D : ℝ → ℤ) (z : ℝ → ℝ) (hz : Tendsto z atTop atTop)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdata : ∀ᶠ L : ℝ in atTop,
      MomentIntervalInput ρ C₀ B L (J L) (D L) (N L) (X L) (Y L) (P L) (z L))
    (hsaving : ∀ j ≤ M, ∀ k ≤ M, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (N L*N L),
        maxReducedProgressionError (P L) (Y L) q) ≤
      (Y L:ℝ) / (z L)^(2*(j+k+1)+3+⌈((2:ℝ)^(j+k))^2⌉₊)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / (Y L:ℝ) -
      ∑ j ∈ Finset.range (M+1),
        momentClassCoefficient (J L) (⌊Real.log (D L:ℝ)/4⌋₊) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hinput⟩ := moment_envelope_input_of_interval_error
  apply normalized_second_moment_under_radius_budget M w χ ρ r C₀ B
    hρ hr hC₀ hB hw hwcompact hχ hcut hvanish J N P (fun L => (Y L:ℝ)) D hbase
  · intro j hj k hk
    filter_upwards [hdata,hsaving j hj k hk,hz.eventually_ge_atTop C] with L h hs hCz
    refine ⟨D L,C*(Y L:ℝ)*(z L)^2,z L,maxReducedProgressionError (P L) (Y L),3,?_⟩
    apply hinput j k ρ C₀ L (J L) (D L) (N L) (X L) (Y L) (P L) (z L)
      h.listSize h.scale h.shiftPositive h.shiftUpper h.cutoff h.cutoffLarge h.logLarge
      h.zLarge hCz h.logBound h.intervalLog h.cutoffInInterval h.primes hs
    intro S T hs ht hS hT
    exact appended_subset_shifts_bounded (J L) S T (D L) hs ht hS hT h.shiftNonzero h.shiftBound
  · filter_upwards [hdata] with L h
    exact h.radius
  · filter_upwards [hdata] with L h
    exact ⟨h.shiftPositive,h.shiftNonzero,h.shiftBound,h.budget⟩

#print axioms radius_second_moment_of_unweighted_interval_saving

theorem radius_second_moment_of_separated_interval_saving
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ B : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (N X Y : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (D : ℝ → ℤ) (z : ℝ → ℝ) (hz : Tendsto z atTop atTop)
    (hsep : ∀ᶠ L : ℝ in atTop, D L < (X L:ℤ))
    (hdata : ∀ᶠ L : ℝ in atTop,
      MomentIntervalInput ρ C₀ B L (J L) (D L) (N L) (X L) (Y L) (P L) (z L))
    (hsaving : ∀ j ≤ M, ∀ k ≤ M, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (N L*N L),
        maxReducedProgressionError (P L) (Y L) q) ≤
      (Y L:ℝ) / (z L)^(2*(j+k+1)+3+⌈((2:ℝ)^(j+k))^2⌉₊)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / (Y L:ℝ) -
      ∑ j ∈ Finset.range (M+1),
        momentClassCoefficient (J L) (⌊Real.log (D L:ℝ)/4⌋₊) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)) atTop (𝓝 0) := by
  have hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0) := by
    filter_upwards [hdata,hsep,eventually_gt_atTop (0:ℝ)] with L h hs hL
    refine ⟨hL,?_,?_⟩
    · have hcutoff := h.cutoff
      have heq : (ρ+ρ)*L = ρ*L + ρ*L := by ring
      rw [heq, Real.exp_add] at hcutoff
      have hN : 0 ≤ (N L:ℝ) := Nat.cast_nonneg _
      have he := Real.exp_pos (ρ*L)
      nlinarith
    · intro n hn a ha
      have hnX : (X L:ℤ) ≤ n := by exact_mod_cast (h.primes n hn).2.1
      have haD := (abs_le.mp (h.shiftBound a ha)).1
      omega
  exact radius_second_moment_of_unweighted_interval_saving M w χ ρ r C₀ B
    hρ hr hC₀ hB hw hwcompact hχ hcut hvanish J N X Y P D z hz hbase hdata hsaving

#print axioms radius_second_moment_of_separated_interval_saving
end PrimeShifts
