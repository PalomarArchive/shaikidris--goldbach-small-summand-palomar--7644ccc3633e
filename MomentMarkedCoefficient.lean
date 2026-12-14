module
public import MomentMarkedAssembled
public import MomentFourthSingularGrouping
public import MomentMarkedUnionScale
public import MomentA3Assembly
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped Topology SchwartzMap ContDiff

/-- Marking one member of a (j+1)-subset counts that subset exactly j+1
times, for an arbitrary weight depending on the full subset. -/
theorem marked_subset_sum_reindex (J : Finset ℤ) (j : ℕ) (H : Finset ℤ → ℝ) :
    (∑ a ∈ J, ∑ S ∈ (J.erase a).powersetCard j, H (insert a S)) =
      (j+1 : ℝ) * ∑ T ∈ J.powersetCard (j+1), H T := by
  classical
  have hbij (a : ℤ) (ha : a ∈ J) :
      (∑ S ∈ (J.erase a).powersetCard j, H (insert a S)) =
        ∑ T ∈ (J.powersetCard (j+1)).filter (fun T => a ∈ T), H T := by
    apply Finset.sum_bij (fun S _ => insert a S)
    · intro S hS
      obtain ⟨hSJ,hs⟩ := Finset.mem_powersetCard.mp hS
      have hna : a ∉ S := fun h => (Finset.notMem_erase a J) (hSJ h)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Finset.mem_insert_self _ _⟩
      · exact Finset.insert_subset ha (Finset.Subset.trans hSJ (Finset.erase_subset _ _))
      · rw [Finset.card_insert_of_notMem hna,hs]
    · intro S hS T hT heq
      have hs := (Finset.mem_powersetCard.mp hS).1
      have ht := (Finset.mem_powersetCard.mp hT).1
      have hns : a ∉ S := fun h => (Finset.notMem_erase a J) (hs h)
      have hnt : a ∉ T := fun h => (Finset.notMem_erase a J) (ht h)
      have hh := congrArg (Finset.erase · a) heq
      simpa [Finset.erase_insert,hns,hnt] using hh
    · intro T hT
      obtain ⟨hTJ,haT⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTJ,hcard⟩ := Finset.mem_powersetCard.mp hTJ
      refine ⟨T.erase a,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Finset.insert_erase haT⟩
      · exact Finset.erase_subset_erase a hTJ
      · rw [Finset.card_erase_of_mem haT,hcard]
        omega
    · intro S hS
      rfl
  calc
    _ = ∑ a ∈ J, ∑ T ∈ (J.powersetCard (j+1)).filter (fun T => a ∈ T), H T := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hbij a ha
    _ = ∑ T ∈ J.powersetCard (j+1), ∑ a ∈ J, if a ∈ T then H T else 0 := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = (j+1 : ℝ) * ∑ T ∈ J.powersetCard (j+1), H T := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      obtain ⟨hTJ,hcard⟩ := Finset.mem_powersetCard.mp hT
      have hfilter : J.filter (fun a => a ∈ T) = T := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨hTJ h,h⟩⟩
      rw [← Finset.sum_filter,hfilter]
      simp [hcard]

/-- The singular-series weight attached to a set of distinct shifts. -/
noncomputable def markedSetWeight (L : ℝ) (T : Finset ℤ) : ℂ :=
  ((L:ℂ)^(-(T.card:ℤ))) *
    ∏' p : ℕ, singularPrimeFactor T.card (T.orderEmbOfFin rfl) p

/-- Repeated marker and subset coordinates have the same singular series
and scale as the underlying set of distinct shifts. -/
theorem marked_diagonal_weight_eq_set (L : ℝ) (a : ℤ) (S : Finset ℤ) (j : ℕ)
    (hs : S.card = j) :
    markedScale L a (markedSubsetList j S) * markedSingular a (markedSubsetList j S) =
      markedSetWeight L (insert a S) := by
  classical
  have hvalues : shiftValues (markedShift a (markedSubsetList j S)) = insert a S := by
    have hh := marked_shiftValues_eq_insert a S S hs hs
    simpa only [markedShift,markedSubsetList,dite_eq_left hs,dite_true,Finset.union_self] using hh
  have hprod : markedSingular a (markedSubsetList j S) =
      ∏' p : ℕ, singularPrimeFactor (insert a S).card ((insert a S).orderEmbOfFin rfl) p := by
    apply singular_series_of_equal_shiftValues
    rw [hvalues]
    exact ((insert a S).image_orderEmbOfFin_univ rfl).symm
  simp only [markedScale,markedSetWeight,hvalues,hprod]

/-- Summing the actual marked diagonal main coefficients over all marked
shifts produces the manuscript's (j+1) multiplicity. -/
theorem marked_diagonal_main_sum_reindex (M j : ℕ) (w χ G : ℝ → ℝ)
    (J : Finset ℤ) (L : ℝ) :
    (∑ a ∈ J, markedMomentDimensionMain M j w χ G J a L) =
      (j+1 : ℝ) * ∑ T ∈ J.powersetCard (j+1),
        (markedSetWeight L T * (markedSquareCoefficient M j w χ G : ℂ)).re := by
  classical
  let H : Finset ℤ → ℝ := fun T => (markedSetWeight L T * (markedSquareCoefficient M j w χ G : ℂ)).re
  have he : (∑ a ∈ J, markedMomentDimensionMain M j w χ G J a L) =
      ∑ a ∈ J, ∑ S ∈ (J.erase a).powersetCard j, H (insert a S) := by
    apply Finset.sum_congr rfl
    intro a ha
    unfold markedMomentDimensionMain
    apply Finset.sum_congr rfl
    intro S hS
    have hs := (Finset.mem_powersetCard.mp hS).2
    dsimp [H]
    rw [marked_diagonal_weight_eq_set L a S j hs]
  rw [he, marked_subset_sum_reindex]

/-- The set-based marked weights obey the existing uniform singular-series
average, with the reduced-class normalization of (A.3). -/
theorem marked_set_weight_average_uniform (j : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      let W := ∏ p ∈ primeCutoff K, p
      let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
      let b := d/L
      ‖(∑ T ∈ J.powersetCard j, markedSetWeight L T) - (reducedClassCoefficient J W j b : ℂ)‖ ≤
        (C / Real.log K) * reducedClassCoefficient J W j b := by
  classical
  obtain ⟨C,hC,hest⟩ := singular_subset_average_uniform j A hA
  refine ⟨C,hC,?_⟩
  intro J D K L hnz hD hbound hK hscale hL
  have hh := hest J D K L hnz hD hbound hK hscale hL
  dsimp only at hh ⊢
  have he : (∑ T ∈ J.powersetCard j, (if hc : T.card = j then
      ((L:ℂ)^j)⁻¹ * (∏' p : ℕ, singularPrimeFactor j (T.orderEmbOfFin hc) p) else 0)) =
      ∑ T ∈ J.powersetCard j, markedSetWeight L T := by
    apply Finset.sum_congr rfl
    intro T hT
    have hs := (Finset.mem_powersetCard.mp hT).2
    subst j
    simp [markedSetWeight,zpow_neg,zpow_natCast]
  rw [he] at hh
  exact hh

/-- The sum of marked diagonal main coefficients has the manuscript's
(j+1) reduced-class coefficient, up to the uniform singular-series error. -/
theorem marked_diagonal_main_average_uniform (M j : ℕ) (w χ G : ℝ → ℝ)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      let W := ∏ p ∈ primeCutoff K, p
      let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
      let b := d/L
      |(∑ a ∈ J, markedMomentDimensionMain M j w χ G J a L) -
        (j+1 : ℝ) * markedSquareCoefficient M j w χ G * reducedClassCoefficient J W (j+1) b| ≤
      (j+1 : ℝ) * |markedSquareCoefficient M j w χ G| *
        ((C / Real.log K) * reducedClassCoefficient J W (j+1) b) := by
  classical
  obtain ⟨C,hC,hest⟩ := marked_set_weight_average_uniform (j+1) A hA
  refine ⟨C,hC,?_⟩
  intro J D K L hnz hD hbound hK hscale hL
  have hh := hest J D K L hnz hD hbound hK hscale hL
  dsimp only at hh ⊢
  rw [marked_diagonal_main_sum_reindex]
  have hre := Complex.abs_re_le_norm ((∑ T ∈ J.powersetCard (j+1), markedSetWeight L T) -
    (reducedClassCoefficient J (∏ p ∈ primeCutoff K, p) (j+1)
      ((∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1))/L) : ℂ))
  simp only [Complex.sub_re,Complex.ofReal_re] at hre
  have hsmall := hre.trans hh
  simp only [Complex.re_sum] at hsmall
  have he : (∑ T ∈ J.powersetCard (j+1),
      (markedSetWeight L T * (markedSquareCoefficient M j w χ G : ℂ)).re) =
      (∑ T ∈ J.powersetCard (j+1), (markedSetWeight L T).re) * markedSquareCoefficient M j w χ G := by
    simp [Complex.mul_re, ← Finset.sum_mul]
  rw [he]
  have hfactor : (j+1 : ℝ) * ((∑ T ∈ J.powersetCard (j+1), (markedSetWeight L T).re) *
      markedSquareCoefficient M j w χ G) -
      (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        reducedClassCoefficient J (∏ p ∈ primeCutoff K, p) (j+1)
          ((∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1))/L) =
      ((j+1 : ℝ) * markedSquareCoefficient M j w χ G) *
        ((∑ T ∈ J.powersetCard (j+1), (markedSetWeight L T).re) -
          reducedClassCoefficient J (∏ p ∈ primeCutoff K, p) (j+1)
            ((∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1))/L)) := by ring
  rw [hfactor,abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ j+1)]
  exact mul_le_mul_of_nonneg_left hsmall (by positivity)

#print axioms marked_diagonal_main_average_uniform
#print axioms marked_set_weight_average_uniform
#print axioms marked_diagonal_main_sum_reindex
#print axioms marked_diagonal_weight_eq_set
#print axioms marked_subset_sum_reindex
end PrimeShifts
