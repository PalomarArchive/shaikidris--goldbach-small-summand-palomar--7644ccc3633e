module
public import Goldbach.PairOrdinaryPrimeSupply
public import Goldbach.PairTheoremTwoCoefficient
public import PrimeShiftsRH

@[expose] public section

/-! # Prime inputs to the logarithmic cutoff on prescribed blocks -/

namespace Goldbach
open Filter Finset Real
open scoped Topology

theorem blockPrimeCountMean_rh (h : RiemannHypothesis) {θ : ℝ}
    (hθ : 1/2 < θ) (hθ' : θ ≤ 1) : BlockPrimeCountMean θ := by
  unfold BlockPrimeCountMean
  apply (PrimeShifts.power_block_normalized_count_rh h hθ hθ').congr
  intro X
  ring

/-- Both sides of the critical cutoff hold simultaneously under ordinary RH. -/
theorem criticalCutoff_twoFractions_rh (h : RiemannHypothesis)
    (c : ℝ) (hc : 0 < c) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (3 / 4 : ℝ)
      let k := ⌊c * Real.log X * Real.log (Real.log X)⌋₊
      δ ≤ (((evenBlock X Y).filter (fun N => 0 < smallGoldbachCount k N)).card : ℝ) /
        ((evenBlock X Y).card : ℝ) ∧
      ε ≤ (exceptionalEvenCount X Y k : ℝ) / ((evenBlock X Y).card : ℝ) :=
  criticalCutoff_twoFractions_of_shortIntervalPrimeSupply c hc
    (PrimeShifts.short_interval_prime_supply_rh h (by norm_num) (by norm_num))

open PrimeShifts

/-- The primitive estimates at the growing modulus include every fixed
primorial. The same centering function works for modulus one and all
the reduced classes, allowing direct subtraction of the prime total. -/
theorem fixedPrimorial_error_grh (h : DirichletGRH) (w : ℕ) :
    ∃ F : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : ℕ, 0 < q → q ∣ primorial w → ∀ a : ℕ, a.Coprime q →
        |(primeClassPrefix q a n : ℝ) - F n / q.totient| ≤ C * √(n:ℝ) * log n + 2*q := by
  obtain ⟨B,C,hC,he⟩ := completePrimitivePrimeEstimate_of_mangoldt
    (completeWeighted_of_grh_ordinary h (ordinaryChebyshevSqrtEstimate_grh h))
  let F := fun n : ℕ => B + ∫ t in (2:ℝ)..(n:ℝ), 1 / log t
  have ht : Tendsto (fun X : ℝ => exp (log X / log (log X))) atTop atTop :=
    tendsto_exp_atTop.comp (reduced_window_ratio_tendsto.comp tendsto_log_atTop)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨F,C,hC,?_⟩
  filter_upwards [hn.eventually he, (ht.comp hn).eventually_ge_atTop (_root_.primorial w:ℝ),
    (tendsto_log_atTop.comp hn).eventually (eventually_gt_atTop 1)] with n hE hw hL q hq hd a ha
  obtain ⟨W,hW⟩ := largestCoverPrimorial_exists (n:ℝ) hL
  have hw' := hW.2.2 w hw
  -- The Goldbach primorial uses p < w, whereas Mathlib uses p ≤ w.
  have hstrict : primorial w ∣ _root_.primorial w := by
    unfold primorial _root_.primorial
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.filter_subset_filter Nat.Prime
      (Finset.range_mono (Nat.le_succ w)))
  have hdiv : _root_.primorial w ∣ W := by
    obtain ⟨m,hm⟩ := hW.1
    rw [hm] at hw' ⊢
    rcases le_total w m with hwm|hmw
    · exact primorial_dvd_primorial hwm
    · rw [le_antisymm hw' (primorial_mono hmw)]
  let : NeZero q := ⟨hq.ne'⟩
  apply primeClassPrefix_error_of_primitive ha
  intro d hqd χ hχ
  have hh := hE W hW d (hqd.trans (hd.trans (hstrict.trans hdiv))) χ hχ n le_rfl (by linarith)
  simpa only [F,Nat.floor_natCast] using hh

end Goldbach
