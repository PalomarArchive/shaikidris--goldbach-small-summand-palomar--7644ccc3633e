module
public import MomentPrimeSourceAssembly
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The explicit errors in the prime-source moment assembly sum with union
size, rather than charging every pair the worst single-pair scale. -/
theorem fixed_dimension_prime_source_error_sum
    (J : Finset ℤ) (j b : ℕ) (L C A : ℝ)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    (∑ S ∈ J.powerset.filter (fun S => S.card = j),
      ∑ T ∈ J.powerset.filter (fun T => T.card = j),
        fixedDimensionPointError j L C b A S T) ≤
      ((J.card : ℝ)^(j+j)) * A +
        (C * (Real.log L)^b / Real.sqrt L) *
          ∑ t ∈ Finset.range (j+j+1), ((4 * J.card : ℝ) / L)^t := by
  classical
  let F := J.powerset.filter (fun S => S.card = j)
  let Q := F.product F
  let R : ℝ := C * (Real.log L)^b / Real.sqrt L
  have hLpos : 0 < L := by linarith
  have hR : 0 ≤ R := by
    dsimp [R]
    have hlog := Real.log_nonneg hL
    positivity
  have hQ : Q ⊆ J.powerset.product J.powerset := by
    intro p hp
    have ⟨h1,h2⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1,
      (Finset.mem_filter.mp h2).1⟩
  have hdim : ∀ p ∈ Q, p.1.card = j ∧ p.2.card = j := by
    intro p hp
    have ⟨h1,h2⟩ := Finset.mem_product.mp hp
    exact ⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩
  have hK : ∀ p ∈ Q, (p.1 ∪ p.2).card ≤ j+j := by
    intro p hp
    have h := Finset.card_union_le p.1 p.2
    simpa [(hdim p hp).1, (hdim p hp).2] using h
  let e : Finset ℤ × Finset ℤ → ℝ := fun p =>
    fixedDimensionPointError j L C b A p.1 p.2
  have hpoint : ∀ p ∈ Q, |e p| ≤ A + R * L^(-((p.1 ∪ p.2).card : ℤ)) := by
    intro p hp
    obtain ⟨hs,ht⟩ := hdim p hp
    have hnonneg : 0 ≤ A + R * L^(-((p.1 ∪ p.2).card : ℤ)) :=
      add_nonneg hA (mul_nonneg hR (zpow_nonneg hLpos.le _))
    dsimp [e, fixedDimensionPointError]
    rw [dite_eq_left hs, dite_eq_left ht, paired_shift_scale_norm p.1 p.2 hs ht L hLpos.le]
    dsimp [R] at *
    convert le_of_eq (abs_of_nonneg hnonneg) using 1 <;> ring
  have hsum := subsetPairs_total_error_bound_bounded J Q (j+j) hQ hK L A R hLpos hR e hpoint
  have hcard : (Q.card : ℝ) ≤ (J.card : ℝ)^(j+j) := by
    exact_mod_cast subsetPairs_fixed_dimensions_card_le J Q j j hQ hdim
  have habs : (∑ p ∈ Q, e p) ≤ |∑ p ∈ Q, e p| := le_abs_self _
  have hfinal := le_trans habs hsum
  have hfinal' : (∑ p ∈ Q, e p) ≤ (J.card : ℝ)^(j+j) * A +
      R * ∑ t ∈ Finset.range (j+j+1), ((4 * J.card : ℝ) / L)^t := by
    calc
      _ ≤ (Q.card : ℝ) * A + R * ∑ t ∈ Finset.range (j+j+1),
          ((4 * J.card : ℝ) / L)^t := hfinal
      _ ≤ _ := by gcongr
  dsimp only [Q, e] at hfinal'
  rw [Finset.product_eq_sprod, Finset.sum_product] at hfinal'
  simpa only [F, R] using hfinal'

#print axioms fixed_dimension_prime_source_error_sum
end PrimeShifts
