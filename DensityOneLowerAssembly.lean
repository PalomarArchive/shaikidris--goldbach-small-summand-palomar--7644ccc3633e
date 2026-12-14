module
public import DensityOneUpper
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

/-! Finite moment and asymptotic assembly for the lower direction.
The arithmetic moment estimates remain separate inputs. -/

namespace PrimeShifts

open Filter Finset Real

/-- The weighted second/first mixed and fourth moments force positive
measure for the event that the hit count vanishes. -/
theorem weighted_zero_hits_of_moments {ι : Type*} (S : Finset ι)
    (w z : ι → ℝ) (hits : ι → ℕ) (a b : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ha : 0 ≤ a) (hb : 0 < b)
    (hmass : a ≤ (∑ i ∈ S, w i * (z i)^2) -
      ∑ i ∈ S, w i * (hits i : ℝ) * (z i)^2)
    (hfourth : (∑ i ∈ S, w i * (z i)^4) ≤ b) :
    a^2 / b ≤ ∑ i ∈ S.filter (fun i => hits i = 0), w i := by
  let K := S.filter (fun i => hits i = 0)
  have hK i (hi : i ∈ K) := (mem_filter.mp hi).1
  have hpos i (hi : i ∈ S) : 0 ≤ w i * (z i)^2 := mul_nonneg (hw i hi) (sq_nonneg _)
  have hgap : a ≤ ∑ i ∈ K, w i * (z i)^2 := by
    apply hmass.trans
    rw [← sum_sub_distrib]
    simp only [K, sum_filter]
    apply sum_le_sum
    intro i hi
    by_cases hh : hits i = 0
    · simp [hh]
    · rw [ite_eq_right hh]
      have h1 : (1 : ℝ) ≤ hits i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
      have hm := mul_le_mul_of_nonneg_right h1 (hpos i hi)
      rw [one_mul] at hm
      linarith
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul K
    (fun i hi => hw i (hK i hi))
    (fun i hi => mul_nonneg (hw i (hK i hi)) (by positivity : 0 ≤ (z i)^4))
    (fun i _ => (show (w i * (z i)^2)^2 ≤ w i * (w i * (z i)^4) by ring_nf; rfl))
  have hfourthK : (∑ i ∈ K, w i * (z i)^4) ≤ b := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans hfourth
    intro i hi _
    exact mul_nonneg (hw i hi) (by positivity)
  have hwK : 0 ≤ ∑ i ∈ K, w i := sum_nonneg (fun i hi => hw i (hK i hi))
  apply (div_le_iff₀ hb).2
  have hsq : a ^ 2 ≤ (∑ i ∈ K, w i * (z i)^2)^2 := by
    gcongr
  exact hsq.trans (hc.trans (mul_le_mul_of_nonneg_left hfourthK hwK))

/-- The moment estimates for a single list, in a measure whose atom weights
are at most `C` times the uniform prime mass. -/
def PrimeMissMoments (x y : ℝ) (H : Finset ℤ) (a b C : ℝ) : Prop :=
  let P := primesInBlock x y
  ∃ (w z : ℕ → ℝ) (hits : ℕ → ℕ),
    (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ C / P.card) ∧
    (∀ p ∈ P, hits p = 0 ↔ p ∉ coveredPrimes x y H) ∧
    a ≤ (∑ p ∈ P, w p * (z p)^2) - (∑ p ∈ P, w p * (hits p : ℝ) * (z p)^2) ∧
    (∑ p ∈ P, w p * (z p)^4) ≤ b

/-- Convert the moment bounds into the cardinality obstruction consumed
by the necessity direction. -/
theorem primeMissFraction_ge_of_moments
    (x y : ℝ) (H : Finset ℤ) (a b C : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 < C)
    (hm : PrimeMissMoments x y H a b C) :
    a^2 / b / C ≤ (((primesInBlock x y) \ coveredPrimes x y H).card : ℝ) /
      (primesInBlock x y).card := by
  classical
  let P := primesInBlock x y
  obtain ⟨w, z, hits, hw, hhit, h2, h4⟩ := hm
  have hzero := weighted_zero_hits_of_moments P w z hits a b
    (fun p hp => (hw p hp).1) ha hb h2 h4
  have hset : P.filter (fun p => hits p = 0) = P \ coveredPrimes x y H := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpP, hz⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨hpP, (hhit p hpP).mp hz⟩
    · intro hp
      obtain ⟨hpP, hm⟩ := mem_sdiff.mp hp
      exact mem_filter.mpr ⟨hpP, (hhit p hpP).mpr hm⟩
  rw [hset] at hzero
  have hsum : (∑ p ∈ P \ coveredPrimes x y H, w p) ≤
      (((P \ coveredPrimes x y H).card : ℝ) / P.card) * C := by
    calc
      _ ≤ ∑ _ ∈ P \ coveredPrimes x y H, C / P.card := by
        apply sum_le_sum
        intro p hp
        exact (hw p (mem_sdiff.mp hp).1).2
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul]
        ring
  exact (div_le_iff₀ hC).2 (hzero.trans hsum)

/-- A vanishing missed fraction must escape every region on which the
obstruction provides a uniform positive lower bound. -/
private theorem tendsto_atTop_of_miss_obstruction {f miss : ℝ → ℝ}
    (hmiss : Tendsto miss atTop (nhds 0))
    (hob : ∀ C : ℝ, 0 < C → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ x : ℝ in atTop, f x ≤ C → δ ≤ miss x) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  obtain ⟨δ, hδ, he⟩ := hob (max c 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  filter_upwards [he, hmiss.eventually (eventually_lt_nhds hδ)] with x he hsmall
  by_contra! hf
  exact (not_lt_of_ge (he (hf.le.trans (le_max_left _ _)))) hsmall

/-- The fraction of primes of a block missed by the chosen in-block shifts. -/
noncomputable def inBlockMissFraction (x y : ℝ) (H : Finset ℤ) : ℝ :=
  (((primesInBlock x y) \ coveredPrimesInBlock x y H).card : ℝ) /
    (primesInBlock x y).card

/-- Interface to the arithmetic obstructions in Theorem 3. Both estimates
are uniform in the list, and use the weaker destination convention allowing
external primes. -/
structure DensityOneObstructions (θ : ℝ) (D : ℝ → ℝ) : Prop where
  boundedRadius : ∀ C : ℝ, 0 < C → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ x : ℝ in atTop, D x / log x ≤ C →
      ∀ H : Finset ℤ, AdmissibleShifts (D x) H →
        δ ≤ (((primesInBlock x (x ^ θ)) \ coveredPrimes x (x ^ θ) H).card : ℝ) /
          (primesInBlock x (x ^ θ)).card
  boundedBudget : Tendsto (fun x : ℝ => D x / log x) atTop atTop →
    ∀ C : ℝ, 0 < C → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ H : Finset ℤ, AdmissibleShifts (D x) H →
        (H.card : ℝ) * log (log (D x / log x)) / log x ≤ C →
          δ ≤ (((primesInBlock x (x ^ θ)) \ coveredPrimes x (x ^ θ) H).card : ℝ) /
            (primesInBlock x (x ^ θ)).card

/-- Uniform moment estimates for each of the two obstruction regimes. -/
structure DensityOneMomentBounds (θ : ℝ) (D : ℝ → ℝ) : Prop where
  radius : ∀ R : ℝ, 0 < R → ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, D x / log x ≤ R →
      ∀ H : Finset ℤ, AdmissibleShifts (D x) H → PrimeMissMoments x (x ^ θ) H a b C
  budget : Tendsto (fun x : ℝ => D x / log x) atTop atTop →
    ∀ R : ℝ, 0 < R → ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧
      ∀ᶠ x : ℝ in atTop, ∀ H : Finset ℤ, AdmissibleShifts (D x) H →
        (H.card : ℝ) * log (log (D x / log x)) / log x ≤ R →
          PrimeMissMoments x (x ^ θ) H a b C

/-- Uniform weights for both regimes supply both uniform obstructions. -/
theorem densityOneObstructions_of_moments {θ : ℝ} {D : ℝ → ℝ}
    (hm : DensityOneMomentBounds θ D) : DensityOneObstructions θ D := by
  constructor
  · intro R hR
    obtain ⟨a, b, C, ha, hb, hC, he⟩ := hm.radius R hR
    refine ⟨a^2 / b / C, by positivity, ?_⟩
    filter_upwards [he] with x he hx H hH
    exact primeMissFraction_ge_of_moments x (x ^ θ) H a b C ha.le hb hC (he hx H hH)
  · intro hD R hR
    obtain ⟨a, b, C, ha, hb, hC, he⟩ := hm.budget hD R hR
    refine ⟨a^2 / b / C, by positivity, ?_⟩
    filter_upwards [he] with x he H hH hx
    exact primeMissFraction_ge_of_moments x (x ^ θ) H a b C ha.le hb hC (he H hH hx)

private theorem externalMissFraction_le (x y : ℝ) (H : Finset ℤ) :
    (((primesInBlock x y) \ coveredPrimes x y H).card : ℝ) / (primesInBlock x y).card
      ≤ inBlockMissFraction x y H := by
  classical
  have hcov : coveredPrimesInBlock x y H ⊆ coveredPrimes x y H := by
    intro p hp
    obtain ⟨hpP, h, hh, q, hqP, hq⟩ := mem_filter.mp hp
    have hqp : q.Prime := (mem_filter.mp hqP).2
    exact mem_filter.mpr ⟨hpP, h, hh, by rw [hq]; positivity, by simpa [hq] using hqp⟩
  have hsub : (primesInBlock x y \ coveredPrimes x y H) ⊆
      (primesInBlock x y \ coveredPrimesInBlock x y H) := by
    intro p hp
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1, fun hm => (mem_sdiff.mp hp).2 (hcov hm)⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)

/-- Given the two uniform obstructions, a density-one cover forces radius
and budget divergence on the original scale. -/
theorem densityOneCover_necessary_of_obstructions (θ : ℝ) (D B : ℝ → ℝ)
    (ob : DensityOneObstructions θ D) (H : ℝ → Finset ℤ)
    (hH : ∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧ ((H x).card : ℝ) ≤ B x)
    (hmiss : Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (nhds 0)) :
    Tendsto (fun x : ℝ => D x / log x) atTop atTop ∧
      Tendsto (fun x : ℝ => B x * log (log (D x / log x)) / log x) atTop atTop := by
  have hD : Tendsto (fun x : ℝ => D x / log x) atTop atTop := by
    refine tendsto_atTop_of_miss_obstruction hmiss fun C hC => ?_
    obtain ⟨δ, hδ, he⟩ := ob.boundedRadius C hC
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [he, hH] with x he hx hD
    exact (he hD (H x) hx.1).trans (externalMissFraction_le x (x ^ θ) (H x))
  refine ⟨hD, tendsto_atTop_of_miss_obstruction hmiss (fun C hC => ?_)⟩
  obtain ⟨δ, hδ, he⟩ := ob.boundedBudget hD C hC
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [he, hH, hD.eventually_ge_atTop (exp 1), eventually_gt_atTop (1 : ℝ)]
    with x he hx hd hX hB
  have hlog : 1 ≤ log (D x / log x) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hd)).mpr hd
  have hs : ((H x).card : ℝ) * log (log (D x / log x)) / log x
        ≤ B x * log (log (D x / log x)) / log x := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx.2 (Real.log_nonneg hlog)) (Real.log_pos hX).le
  exact (he (H x) hx.1 (hs.trans hB)).trans (externalMissFraction_le x (x ^ θ) (H x))

/-- Assemble the density-one criterion with the analytic inputs explicit.
The sufficient direction uses a positive-only progression. -/
theorem densityOneCover_iff_of_obstructions
    (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1) (hs : ShortIntervalPrimeSupply θ)
    (D B : ℝ → ℝ) (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x) (ob : DensityOneObstructions θ D) :
    (∃ H : ℝ → Finset ℤ,
      (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧ ((H x).card : ℝ) ≤ B x) ∧
      Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (nhds 0)) ↔
    Tendsto (fun x : ℝ => D x / log x) atTop atTop ∧
      Tendsto (fun x : ℝ => B x * log (log (D x / log x)) / log x) atTop atTop := by
  constructor
  · rintro ⟨H, hH, hmiss⟩
    exact densityOneCover_necessary_of_obstructions θ D B ob H hH hmiss
  · rintro ⟨hD, hB⟩
    obtain ⟨H, hH, hmiss⟩ := densityOneCover_of_budget θ hθ hθle hs D B hcap hD hB
    exact ⟨H, hH.mono (fun _ hx => ⟨hx.1, hx.2.2.1⟩), hmiss⟩

/-- Downstream root for Theorem 3, starting at its two uniform moment
estimates and the prime-supply lower bound. -/
theorem densityOneCover_iff_of_moments
    (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1) (hs : ShortIntervalPrimeSupply θ)
    (D B : ℝ → ℝ) (hcap : ∀ᶠ x : ℝ in atTop, D x ≤ x) (hm : DensityOneMomentBounds θ D) :
    (∃ H : ℝ → Finset ℤ,
      (∀ᶠ x : ℝ in atTop, AdmissibleShifts (D x) (H x) ∧ ((H x).card : ℝ) ≤ B x) ∧
      Tendsto (fun x : ℝ => inBlockMissFraction x (x ^ θ) (H x)) atTop (nhds 0)) ↔
    Tendsto (fun x : ℝ => D x / log x) atTop atTop ∧
      Tendsto (fun x : ℝ => B x * log (log (D x / log x)) / log x) atTop atTop :=
  densityOneCover_iff_of_obstructions θ hθ hθle hs D B hcap (densityOneObstructions_of_moments hm)

end PrimeShifts

#print axioms PrimeShifts.weighted_zero_hits_of_moments
#print axioms PrimeShifts.densityOneCover_iff_of_obstructions
#print axioms PrimeShifts.densityOneObstructions_of_moments
#print axioms PrimeShifts.densityOneCover_iff_of_moments
