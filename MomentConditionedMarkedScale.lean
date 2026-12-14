module
public import MomentConditionedMixedOffSum
public import MomentConditionedPointBound
public import MomentUnionBounded
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The marked mixed tuple contains the marker and the union of its two
subset lists, even when the two subsets overlap. -/
theorem marked_shiftValues_eq_insert_union (a : ℤ) (S T : Finset ℤ) {j k : ℕ}
    (hs : S.card = j) (ht : T.card = k) :
    shiftValues (Fin.append (fun _ : Fin (1+1) => a)
      (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) = insert a (S ∪ T) := by
  classical
  have hu := paired_shiftValues_eq_union S T hs ht
  apply Finset.ext
  intro x
  simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.addCases with
    | left q => left; simpa only [Fin.append_left] using hi.symm
    | right q =>
      right
      have hm : x ∈ shiftValues (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) := by
        simp only [shiftValues,Finset.mem_image,Finset.mem_univ,true_and]
        exact ⟨q,by simpa only [Fin.append_right] using hi⟩
      simpa only [hu] using hm
  · rintro (rfl | hx)
    · exact ⟨Fin.castAdd (j+k) (0 : Fin (1+1)), by simp⟩
    · rw [← hu] at hx
      simp only [shiftValues,Finset.mem_image,Finset.mem_univ,true_and] at hx
      obtain ⟨q,hq⟩ := hx
      exact ⟨Fin.natAdd (1+1) q, by simpa only [Fin.append_right] using hq⟩

/-- The marker contributes one additional class-density factor to every
marked pair's conditioned Fourier scale. -/
theorem conditioned_marked_scale (L : ℝ) (W : ℕ) (a : ℤ) (S T : Finset ℤ) {j k : ℕ}
    (hs : S.card = j) (ht : T.card = k) (haS : a ∉ S) (haT : a ∉ T) (hL : 0 < L) :
    let h := Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))
    let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
    ‖(L:ℂ)^(-((shiftValues h).card:ℤ)) * ((W:ℂ)/(Nat.totient W:ℂ))^(shiftValues h).card‖ =
      d * d^((S ∪ T).card) := by
  have ha : a ∉ S ∪ T := by simp [haS,haT]
  dsimp only
  rw [conditioned_scale_norm L W _ hL, marked_shiftValues_eq_insert_union a S T hs ht,
    Finset.card_insert_of_notMem ha, pow_succ]
  ring

/-- The total marked Fourier scale is bounded by the selected-list density
and a fixed geometric polynomial, without assuming disjoint subsets. -/
theorem conditioned_marked_scale_sum (L : ℝ) (W : ℕ) (a : ℤ)
    (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ)) (j k : ℕ)
    (hL : 0 < L) (hW : 0 < W)
    (hQ : Q ⊆ J.powerset.product J.powerset)
    (hdim : ∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2) :
    let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
    (∑ p ∈ Q, ‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ)) *
      ((W:ℂ)/(Nat.totient W:ℂ)) ^ (shiftValues (markedPairShift j k a p)).card‖) ≤
      d * ∑ t ∈ Finset.range (j+k+1), (4*(J.card:ℝ)*d)^t := by
  classical
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hd : 0 < d := by dsimp [d]; positivity
  have hK : ∀ p ∈ Q, (p.1 ∪ p.2).card ≤ j+k := by
    intro p hp
    obtain ⟨hs,ht,_,_⟩ := hdim p hp
    simpa [hs,ht] using Finset.card_union_le p.1 p.2
  have hsum := subsetPairs_union_scale_sum_bounded J Q (j+k) hQ hK (1/d) (one_div_pos.mpr hd)
  have heq : (∑ p ∈ Q, ‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ)) *
      ((W:ℂ)/(Nat.totient W:ℂ)) ^ (shiftValues (markedPairShift j k a p)).card‖) =
      d * ∑ p ∈ Q, (1/d)^(-((p.1 ∪ p.2).card:ℤ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hs,ht,haS,haT⟩ := hdim p hp
    rw [show markedPairShift j k a p = Fin.append (fun _ : Fin (1+1) => a)
        (Fin.append (p.1.orderEmbOfFin hs) (p.2.orderEmbOfFin ht)) by
      simp only [markedPairShift,dite_eq_left hs,dite_eq_left ht]]
    rw [conditioned_marked_scale L W a p.1 p.2 hs ht haS haT hL]
    simp [d, one_div, zpow_neg, zpow_natCast, ← inv_pow]
  rw [heq]
  have hh := mul_le_mul_of_nonneg_left hsum hd.le
  simpa only [d,one_div,div_eq_mul_inv,one_mul,inv_inv] using hh

#print axioms marked_shiftValues_eq_insert_union
#print axioms conditioned_marked_scale
#print axioms conditioned_marked_scale_sum
end PrimeShifts
