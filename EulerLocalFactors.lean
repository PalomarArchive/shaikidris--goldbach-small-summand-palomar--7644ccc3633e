module
public import FourierProductBridge
@[expose] public section

namespace PrimeShifts

/-- When two local Euler factors have the same first-order part and the
comparison factor is bounded away from zero, their quotient differs from
one by at most the sum of their remainder bounds divided by that lower
bound. The numerator is allowed to vanish. -/
theorem localFactor_quotient_bound
    (E V main e v : ℂ) (ε η c : ℝ)
    (hE : E = 1 + main + e) (hV : V = 1 + main + v)
    (he : ‖e‖ ≤ ε) (hv : ‖v‖ ≤ η) (hc : 0 < c) (hVlower : c ≤ ‖V‖) :
    ‖E / V - 1‖ ≤ (ε + η) / c := by
  have hVne : V ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hc.trans_le hVlower))
  have hdiff : ‖E - V‖ ≤ ε + η := by
    rw [hE, hV, show (1 + main + e) - (1 + main + v) = e - v by ring]
    exact (norm_sub_le e v).trans (add_le_add he hv)
  have hnorm : ‖E / V - 1‖ = ‖E - V‖ / ‖V‖ := by
    rw [show E / V - 1 = (E - V) / V by field_simp, norm_div]
  rw [hnorm]
  exact (div_le_div_of_nonneg_right hdiff (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg (E - V)).trans hdiff) hc hVlower)

#print axioms localFactor_quotient_bound

end PrimeShifts

namespace PrimeShifts
open Finset

/-- An arbitrary-frequency local inclusion-exclusion sum equals one product
per occupied residue class. Coordinates at the same shift remain distinct. -/
theorem nonemptySubsetSigns_product {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℂ) :
    (∑ U ∈ S.powerset.erase ∅, (-1 : ℂ) ^ U.card * ∏ i ∈ U, z i)
      = (∏ i ∈ S, (1 - z i)) - 1 := by
  classical
  have hfull :
      (∑ U ∈ S.powerset, (-1 : ℂ) ^ U.card * ∏ i ∈ U, z i) =
        ∏ i ∈ S, (1 - z i) := by
    symm
    simpa only [Finset.prod_const_one, one_mul, mul_one] using
      Finset.prod_sub (fun _ => (1 : ℂ)) z S
  have h := sum_erase_add
    (f := fun U : Finset ι => (-1 : ℂ) ^ U.card * ∏ i ∈ U, z i)
    (s := S.powerset) (a := ∅) (by simp)
  simp only [card_empty, pow_zero, prod_empty, mul_one] at h
  rw [hfull] at h
  exact eq_sub_iff_add_eq.mpr h

#print axioms nonemptySubsetSigns_product
end PrimeShifts
