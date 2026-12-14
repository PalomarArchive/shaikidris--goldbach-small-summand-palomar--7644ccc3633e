module
public import MomentFourthMainSum
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap

/-- Ordered four-subset patterns with the specified block dimensions. -/
noncomputable def fourDimensionFamily (J : Finset ℤ) (j k l m : ℕ) :
    Finset ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) :=
  ((J.powerset.filter (fun S => S.card=j)).product (J.powerset.filter (fun T => T.card=k))).product
    ((J.powerset.filter (fun U => U.card=l)).product (J.powerset.filter (fun V => V.card=m)))

/-- A fixed-dimension enumeration of the four shift blocks. The fallback is
used only outside the matching dimension family. -/
noncomputable def fourDimensionShift (j k l m : ℕ)
    (p : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) : Fin ((j+k)+(l+m)) → ℤ := by
  classical
  exact if hj : p.1.1.card=j then if hk : p.1.2.card=k then
    if hl : p.2.1.card=l then if hm : p.2.2.card=m then
      Fin.append (Fin.append (p.1.1.orderEmbOfFin hj) (p.1.2.orderEmbOfFin hk))
        (Fin.append (p.2.1.orderEmbOfFin hl) (p.2.2.orderEmbOfFin hm))
    else 0 else 0 else 0 else 0

/-- Membership supplies the subset and dimension facts needed by the
fixed-dimension analytic estimates. -/
theorem four_dimension_family_facts (J : Finset ℤ) (j k l m : ℕ)
    (p : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) (hp : p ∈ fourDimensionFamily J j k l m) :
    p ∈ (J.powerset.product J.powerset).product (J.powerset.product J.powerset) ∧
    p.1.1.card=j ∧ p.1.2.card=k ∧ p.2.1.card=l ∧ p.2.2.card=m := by
  have ⟨hl,hr⟩ := Finset.mem_product.mp hp
  have ⟨ha,hb⟩ := Finset.mem_product.mp hl
  have ⟨hc,hd⟩ := Finset.mem_product.mp hr
  have ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
  have ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
  have ⟨hc,hc'⟩ := Finset.mem_filter.mp hc
  have ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,Finset.mem_product.mpr ⟨hc,hd⟩⟩,ha',hb',hc',hd'⟩

/-- On the actual family, the encoded shift values are precisely the union
and have at most the sum of the block dimensions. -/
theorem four_dimension_family_shift_union (J : Finset ℤ) (j k l m : ℕ)
    (p : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) (hp : p ∈ fourDimensionFamily J j k l m) :
    shiftValues (fourDimensionShift j k l m p) = fourSubsetUnion p ∧
      (fourSubsetUnion p).card ≤ (j+k)+(l+m) := by
  classical
  obtain ⟨_,hj,hk,hl,hm⟩ := four_dimension_family_facts J j k l m p hp
  have hvalues : shiftValues (fourDimensionShift j k l m p) = fourSubsetUnion p := by
    simp only [fourDimensionShift, dite_eq_left hj, dite_eq_left hk, dite_eq_left hl, dite_eq_left hm,
      shiftValues_append_union, paired_shiftValues_eq_union _ _ hj hk, paired_shiftValues_eq_union _ _ hl hm,
      fourSubsetUnion]
  have hcard1 := Finset.card_union_le p.1.1 p.1.2
  have hcard2 := Finset.card_union_le p.2.1 p.2.2
  have hcard3 := Finset.card_union_le (p.1.1 ∪ p.1.2) (p.2.1 ∪ p.2.2)
  refine ⟨hvalues,?_⟩
  dsimp [fourSubsetUnion]
  omega

/-- The Fourier main terms for every actual fixed-dimension four-block
family are uniformly bounded under the class-size condition. -/
theorem four_dimension_fourier_main_uniform_bound (j k l m : ℕ)
    (W₀ : 𝓢((Fin ((j+k)+(l+m)) → ℝ), ℂ)) (A C₀ : ℝ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      ‖∑ p ∈ fourDimensionFamily J j k l m,
        fourierCorrelationMain W₀ (fourDimensionShift j k l m p) L‖ ≤ H := by
  obtain ⟨H,hH,hbound⟩ := fourier_four_subset_main_sum_uniform_bound W₀ ((j+k)+(l+m)) A C₀ hA hC₀
  refine ⟨H,hH,?_⟩
  intro J D K L hnz hD hsh hK hlog hscale hL hsize
  apply hbound J D K L (fourDimensionFamily J j k l m) (fourDimensionShift j k l m)
    hnz hD hsh hK hlog hscale hL hsize
  · intro p hp
    exact (four_dimension_family_facts J j k l m p hp).1
  · intro p hp
    exact (four_dimension_family_shift_union J j k l m p hp).2
  · intro p hp
    exact (four_dimension_family_shift_union J j k l m p hp).1

/-- The number of fixed-dimension four-block patterns has the expected
polynomial bound in the number of shifts. -/
theorem four_dimension_family_card_le (J : Finset ℤ) (j k l m : ℕ) :
    (fourDimensionFamily J j k l m).card ≤ J.card^((j+k)+(l+m)) := by
  classical
  have hf (n : ℕ) : J.powerset.filter (fun S => S.card=n) = J.powersetCard n := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  have hcount : (fourDimensionFamily J j k l m).card =
      (J.card.choose j * J.card.choose k) * (J.card.choose l * J.card.choose m) := by
    simp only [fourDimensionFamily, hf, Finset.product_eq_sprod, Finset.card_product, Finset.card_powersetCard]
  rw [hcount]
  have h1 := Nat.mul_le_mul (Nat.choose_le_pow J.card j) (Nat.choose_le_pow J.card k)
  have h2 := Nat.mul_le_mul (Nat.choose_le_pow J.card l) (Nat.choose_le_pow J.card m)
  have hh := Nat.mul_le_mul h1 h2
  simpa only [← pow_add] using hh

/-- The fixed-dimension progression and union-scaled analytic errors
aggregate to an explicit polynomial-plus-geometric bound. -/
theorem four_dimension_total_error_bound (J : Finset ℤ) (j k l m : ℕ)
    (L A R : ℝ) (hL : 0 < L) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (e : (Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ) → ℝ)
    (hpoint : ∀ p ∈ fourDimensionFamily J j k l m,
      |e p| ≤ A + R * L^(-((fourSubsetUnion p).card : ℤ))) :
    |∑ p ∈ fourDimensionFamily J j k l m, e p| ≤
      ((J.card:ℝ)^((j+k)+(l+m))) * A +
        R * ∑ t ∈ Finset.range (((j+k)+(l+m))+1), ((16 * J.card : ℝ) / L)^t := by
  have hQ : fourDimensionFamily J j k l m ⊆
      (J.powerset.product J.powerset).product (J.powerset.product J.powerset) := by
    intro p hp
    exact (four_dimension_family_facts J j k l m p hp).1
  have hK : ∀ p ∈ fourDimensionFamily J j k l m,
      (fourSubsetUnion p).card ≤ (j+k)+(l+m) := by
    intro p hp
    exact (four_dimension_family_shift_union J j k l m p hp).2
  have hh := four_subset_total_error_bound J (fourDimensionFamily J j k l m)
    ((j+k)+(l+m)) hQ hK L A R hL hR e hpoint
  have hcard : ((fourDimensionFamily J j k l m).card:ℝ) ≤ (J.card:ℝ)^((j+k)+(l+m)) := by
    exact_mod_cast four_dimension_family_card_le J j k l m
  apply hh.trans
  gcongr

#print axioms four_dimension_family_card_le
#print axioms four_dimension_total_error_bound

#print axioms four_dimension_family_facts
#print axioms four_dimension_family_shift_union
#print axioms four_dimension_fourier_main_uniform_bound
end PrimeShifts
