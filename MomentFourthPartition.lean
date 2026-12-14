module
public import MomentDimensionPartition
public import MomentFourthDimensionMain
@[expose] public section
namespace PrimeShifts
open Finset

/-- Four finite subset sums grouped by the cardinalities of all four blocks. -/
theorem subset_four_sum_by_dimension (A : Finset (Finset ℤ)) (K : ℕ)
    (hK : ∀ S ∈ A, S.card ≤ K) (f : Finset ℤ → Finset ℤ → Finset ℤ → Finset ℤ → ℝ) :
    (∑ S ∈ A, ∑ T ∈ A, ∑ U ∈ A, ∑ V ∈ A, f S T U V) =
      ∑ j ∈ Finset.range (K+1), ∑ k ∈ Finset.range (K+1),
      ∑ l ∈ Finset.range (K+1), ∑ m ∈ Finset.range (K+1),
        ∑ S ∈ A.filter (fun S => S.card = j),
        ∑ T ∈ A.filter (fun T => T.card = k),
        ∑ U ∈ A.filter (fun U => U.card = l),
        ∑ V ∈ A.filter (fun V => V.card = m), f S T U V := by
  classical
  simp_rw [subset_sum_by_dimension A K hK]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  conv_lhs => enter [2, S]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  conv_lhs => enter [2, S, 2, T]; rw [Finset.sum_comm]
  conv_lhs => enter [2, S]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Four subset sums agree with the fixed-dimension family used by the analytic bound. -/
theorem four_dimension_family_sum (J : Finset ℤ) (j k l m : ℕ)
    (f : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ) → ℝ) :
    (∑ p ∈ fourDimensionFamily J j k l m, f p) =
      ∑ S ∈ J.powerset.filter (fun S => S.card = j),
      ∑ T ∈ J.powerset.filter (fun T => T.card = k),
      ∑ U ∈ J.powerset.filter (fun U => U.card = l),
      ∑ V ∈ J.powerset.filter (fun V => V.card = m), f ((S,T),(U,V)) := by
  classical
  simp only [fourDimensionFamily, Finset.product_eq_sprod, Finset.sum_product]

#print axioms four_dimension_family_sum
#print axioms subset_four_sum_by_dimension
end PrimeShifts
