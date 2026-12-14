module
public import MomentFourthShiftValues
public import MomentA3Assembly
@[expose] public section
namespace PrimeShifts
open Finset

/-- Applying a function to shift values commutes with forming their finite
image, including repeated shifts. -/
theorem shiftValues_comp_image {j : ℕ} (h : Fin j → ℤ) (f : ℤ → ℤ) :
    shiftValues (fun i => f (h i)) = (shiftValues h).image f := by
  classical
  simp only [shiftValues, Finset.image_image, Function.comp_def]

/-- Singular-series local factors depend on the set of distinct shifts,
not the length or ordering of the input list. -/
theorem singular_factor_of_equal_shiftValues {j k : ℕ}
    (h : Fin j → ℤ) (g : Fin k → ℤ) (heq : shiftValues h = shiftValues g) (p : ℕ) :
    singularPrimeFactor j h p = singularPrimeFactor k g p := by
  have hres : occupiedNonzeroResidues h p = occupiedNonzeroResidues g p := by
    unfold occupiedNonzeroResidues
    change (shiftValues (fun i => (fun z : ℤ => z % (p:ℤ)) (h i))).erase 0 =
      (shiftValues (fun i => (fun z : ℤ => z % (p:ℤ)) (g i))).erase 0
    rw [shiftValues_comp_image h (fun z => z % (p:ℤ)), shiftValues_comp_image g (fun z => z % (p:ℤ)), heq]
  simp only [singularPrimeFactor, hres, heq]

/-- The complete singular-series product also depends only on distinct
shift values, even when some local factors vanish. -/
theorem singular_series_of_equal_shiftValues {j k : ℕ}
    (h : Fin j → ℤ) (g : Fin k → ℤ) (heq : shiftValues h = shiftValues g) :
    (∏' p : ℕ, singularPrimeFactor j h p) = ∏' p : ℕ, singularPrimeFactor k g p := by
  congr 1
  funext p
  exact singular_factor_of_equal_shiftValues h g heq p

/-- A four-block singular series is the singular series of its union, even
with arbitrary overlaps between the blocks. -/
theorem four_block_singular_series_eq_union (S T U V : Finset ℤ) :
    (∏' p : ℕ, singularPrimeFactor ((S.card+T.card)+(U.card+V.card))
      (Fin.append (Fin.append (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl))
        (Fin.append (U.orderEmbOfFin rfl) (V.orderEmbOfFin rfl))) p) =
    ∏' p : ℕ, singularPrimeFactor ((S ∪ T) ∪ (U ∪ V)).card
      (((S ∪ T) ∪ (U ∪ V)).orderEmbOfFin rfl) p := by
  apply singular_series_of_equal_shiftValues
  rw [four_block_shiftValues_eq_union]
  exact ((S ∪ T) ∪ (U ∪ V)).image_orderEmbOfFin_univ rfl |>.symm

/-- Summing a nonnegative weight of the union over four-subset patterns
costs at most 16^t times the corresponding sum over distinct t-subsets. -/
theorem four_subset_union_weight_sum (J : Finset ℤ) (t : ℕ) (f : Finset ℤ → ℝ)
    (hf : ∀ U ∈ J.powersetCard t, 0 ≤ f U) :
    (∑ p ∈ fourSubsetUnionSize J t, f (fourSubsetUnion p)) ≤
      (16:ℝ)^t * ∑ U ∈ J.powersetCard t, f U := by
  classical
  let Q := fourSubsetUnionSize J t
  have hmap : ∀ p ∈ Q, fourSubsetUnion p ∈ J.powersetCard t := by
    intro p hp
    have ⟨hpJ,ht⟩ := Finset.mem_filter.mp hp
    have ⟨hl,hr⟩ := Finset.mem_product.mp hpJ
    have ⟨ha,hb⟩ := Finset.mem_product.mp hl
    have ⟨hc,hd⟩ := Finset.mem_product.mp hr
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.union_subset (Finset.union_subset (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb))
      (Finset.union_subset (Finset.mem_powerset.mp hc) (Finset.mem_powerset.mp hd)),ht⟩
  have heq := Finset.sum_fiberwise_of_maps_to hmap (fun p => f (fourSubsetUnion p))
  rw [← heq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hU
  have hsub : Q.filter (fun p => fourSubsetUnion p = U) ⊆ fourSubsetPatterns J U := by
    intro p hp
    have ⟨hpQ,hpU⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpQ).1,hpU⟩
  have hc : ((Q.filter (fun p => fourSubsetUnion p = U)).card : ℝ) ≤ (16:ℝ)^t := by
    have h := (Finset.card_le_card hsub).trans (four_subset_patterns_card_le J U)
    have ht := (Finset.mem_powersetCard.mp hU).2
    rw [ht] at h
    exact_mod_cast h
  calc
    _ = ((Q.filter (fun p => fourSubsetUnion p = U)).card : ℝ) * f U := by
      calc
        _ = ∑ _p ∈ Q.filter (fun p => fourSubsetUnion p = U), f U := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by simp
    _ ≤ (16:ℝ)^t * f U := mul_le_mul_of_nonneg_right hc (hf U hU)

/-- The absolute singular-series weights of t-subsets are bounded by the
same reduced-class coefficient that occurs in (A.3). -/
theorem singular_subset_norm_sum_bound (t : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      let W := ∏ p ∈ primeCutoff K, p
      let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
      let b := d/L
      (∑ S ∈ J.powersetCard t, if hc : S.card = t then ‖((L:ℂ)^t)⁻¹ *
        (∏' p : ℕ, singularPrimeFactor t (S.orderEmbOfFin hc) p)‖ else 0) ≤
      (1+C/Real.log K) * reducedClassCoefficient J W t b := by
  classical
  obtain ⟨C,hC,htail⟩ := subset_singular_series_uniform_tail t A hA
  refine ⟨C,hC,?_⟩
  intro J D K L hnz hD hbound hK hscale hL
  let W := ∏ p ∈ primeCutoff K, p
  let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
  let b := d/L
  let w : Finset ℤ → ℝ := fun S => b^t * ((reducedShiftClasses W).filter
    (fun x => ∀ a ∈ S, shiftGoodInClass W x a)).card / (W.totient:ℝ)
  have hd : 0 ≤ d := by
    dsimp [d]
    apply Finset.prod_nonneg
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpp.one_le
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp1)
  have hw : ∀ S, 0 ≤ w S := by intro S; dsimp [w,b]; positivity
  have hdc : (d:ℂ) = ∏ p ∈ primeCutoff K, (p:ℂ)/((p:ℂ)-1) := by simp [d]
  have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hrel : 0 ≤ C/Real.log K := div_nonneg hC hlog.le
  have hpoint : ∀ S ∈ J.powersetCard t, ∀ hc : S.card=t,
      ‖((L:ℂ)^t)⁻¹ * (∏' p : ℕ, singularPrimeFactor t (S.orderEmbOfFin hc) p)‖ ≤
        (1+C/Real.log K)*w S := by
    intro S hS hc
    have hsub := (Finset.mem_powersetCard.mp hS).1
    obtain ⟨e,he,heq⟩ := htail S hc D K (fun a ha => hnz a (hsub ha)) hD
      (fun a ha => hbound a (hsub ha)) hK hscale
    have hid : ((L:ℂ)^t)⁻¹ * (∏' p : ℕ, singularPrimeFactor t (S.orderEmbOfFin hc) p) =
        ((w S:ℝ):ℂ)*(1+e) := by
      dsimp only at heq
      rw [heq]
      dsimp [w,b]
      push_cast
      rw [hdc, div_pow]
      ring
    rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw S)]
    have hone : ‖(1:ℂ)+e‖ ≤ 1+C/Real.log K := by
      have hh := norm_add_le (1:ℂ) e
      simp only [norm_one] at hh
      linarith
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hone (hw S)
  dsimp only
  calc
    _ ≤ ∑ S ∈ J.powersetCard t, (1+C/Real.log K)*w S := by
      apply Finset.sum_le_sum
      intro S hS
      simp only [dif_pos (Finset.mem_powersetCard.mp hS).2]
      exact hpoint S hS (Finset.mem_powersetCard.mp hS).2
    _ = (1+C/Real.log K)*reducedClassCoefficient J W t b := by
      rw [← Finset.mul_sum]
      congr 1
      exact reduced_class_subset_sum_eq_coefficient J W t b

/-- Four-block main-series weights at a fixed union size are controlled by
the (A.3) reduced-class coefficient, uniformly over all overlap patterns. -/
theorem four_subset_singular_weight_sum_bound (t : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      let W := ∏ p ∈ primeCutoff K, p
      let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
      let b := d/L
      (∑ p ∈ fourSubsetUnionSize J t, if hc : (fourSubsetUnion p).card = t then
        ‖((L:ℂ)^t)⁻¹ * (∏' q : ℕ, singularPrimeFactor t
          ((fourSubsetUnion p).orderEmbOfFin hc) q)‖ else 0) ≤
      (16:ℝ)^t * ((1+C/Real.log K) * reducedClassCoefficient J W t b) := by
  classical
  obtain ⟨C,hC,hbound⟩ := singular_subset_norm_sum_bound t A hA
  refine ⟨C,hC,?_⟩
  intro J D K L hnz hD hboundD hK hscale hL
  let W := ∏ p ∈ primeCutoff K, p
  let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
  let b := d/L
  let f : Finset ℤ → ℝ := fun S => if hc : S.card = t then
    ‖((L:ℂ)^t)⁻¹ * (∏' q : ℕ, singularPrimeFactor t (S.orderEmbOfFin hc) q)‖ else 0
  have hf : ∀ U ∈ J.powersetCard t, 0 ≤ f U := by
    intro U hU
    dsimp [f]
    split_ifs <;> positivity
  have hgroup := four_subset_union_weight_sum J t f hf
  have hnorm := hbound J D K L hnz hD hboundD hK hscale hL
  dsimp only at hnorm
  have hmul := mul_le_mul_of_nonneg_left hnorm (show (0:ℝ) ≤ (16:ℝ)^t by positivity)
  exact hgroup.trans hmul

#print axioms four_subset_singular_weight_sum_bound

#print axioms singular_subset_norm_sum_bound

#print axioms shiftValues_comp_image
#print axioms singular_factor_of_equal_shiftValues
#print axioms singular_series_of_equal_shiftValues
#print axioms four_block_singular_series_eq_union
#print axioms four_subset_union_weight_sum
end PrimeShifts
