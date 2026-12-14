module
public import MomentMixedSmooth
public import MomentActualOffDiagonal
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- Two copies of a marked shift, disjoint from two injective lists, leave
every repeated-coordinate block of size at most two. -/
theorem marked_shift_block_card_le_two {j k : ℕ} (a : ℤ)
    (f : Fin j → ℤ) (g : Fin k → ℤ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfa : ∀ i, f i ≠ a) (hga : ∀ i, g i ≠ a) (b : ℤ) :
    (coordinateShiftBlock (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f g)) b).card ≤ 2 := by
  classical
  by_cases hb : b = a
  · have hsub : coordinateShiftBlock (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f g)) b ⊆
        Finset.univ.image (Fin.castAdd (j+k)) := by
      intro q hq
      simp only [coordinateShiftBlock, mem_filter, mem_univ, true_and] at hq
      induction q using Fin.addCases with
      | left q => exact mem_image.mpr ⟨q,mem_univ _,rfl⟩
      | right q =>
        simp only [Fin.append_right, hb] at hq
        induction q using Fin.addCases with
        | left q => exact ((hfa q) (by simpa using hq)).elim
        | right q => exact ((hga q) (by simpa using hq)).elim
    have hh := Finset.card_le_card hsub
    have hi := Finset.card_image_le (s := (Finset.univ : Finset (Fin (1+1)))) (f := Fin.castAdd (j+k))
    simp only [Finset.card_univ, Fintype.card_fin] at hi
    omega
  · have hsub : coordinateShiftBlock (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f g)) b ⊆
        (coordinateShiftBlock (Fin.append f g) b).image (Fin.natAdd (1+1)) := by
      intro q hq
      simp only [coordinateShiftBlock, mem_filter, mem_univ, true_and] at hq
      induction q using Fin.addCases with
      | left q =>
        simp only [Fin.append_left] at hq
        exact (hb hq.symm).elim
      | right q =>
        apply mem_image.mpr
        refine ⟨q,?_,rfl⟩
        simpa only [coordinateShiftBlock, mem_filter, mem_univ, true_and, Fin.append_right] using hq
    have hh := Finset.card_le_card hsub
    have hi := Finset.card_image_le (s := coordinateShiftBlock (Fin.append f g) b) (f := Fin.natAdd (1+1))
    have ht := appendedShiftBlock_card_le_two_light f g hf hg b
    omega

/-- An unmatched deleted-list shift is a singleton even after adjoining the
repeated marker. -/
theorem marked_append_left_unique {j k : ℕ} (a : ℤ) (f : Fin j → ℤ) (g : Fin k → ℤ)
    (hf : Function.Injective f) (i : Fin j) (hai : f i ≠ a) (hn : ∀ q, g q ≠ f i) :
    ∀ q, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f g)) q =
      (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f g)) (Fin.natAdd (1+1) (Fin.castAdd k i)) →
      q = Fin.natAdd (1+1) (Fin.castAdd k i) := by
  intro q hq
  induction q using Fin.addCases with
  | left q =>
    simp only [Fin.append_left,Fin.append_right] at hq
    exact (hai hq.symm).elim
  | right q =>
    simp only [Fin.append_right] at hq
    exact congrArg (Fin.natAdd (1+1)) (append_left_unique f g hf i hn q hq)

/-- The kernel vanishes at an unmatched left shift provided its Fourier
face cancellation holds. -/
theorem marked_kernel_left_singleton_zero {j k : ℕ}
    (W : 𝓢((Fin ((1+1)+(j+k)) → ℝ), ℂ)) (a : ℤ) (f : Fin j → ℤ) (g : Fin k → ℤ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfa : ∀ i, f i ≠ a) (hga : ∀ i, g i ≠ a) (i : Fin j) (hn : ∀ q, g q ≠ f i)
    (hzero : ∀ v : Fin ((1+1)+(j+k)) → ℝ, (∀ q, 0 ≤ v q) →
      v (Fin.natAdd (1+1) (Fin.castAdd k i)) = 0 →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.natAdd (1+1) (Fin.castAdd k i)) : ℂ))) = 0) :
    (∫ y, W y * repeatedCoordinateKernel
      (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f g)) y) = 0 := by
  apply repeated_kernel_singleton_zero W _ _ (marked_append_left_unique a f g hf i (hfa i) hn)
  · exact marked_shift_block_card_le_two a f g hf hg hfa hga
  · exact hzero

theorem marked_append_right_unique {j k : ℕ} (a : ℤ) (f : Fin j → ℤ) (g : Fin k → ℤ)
    (hg : Function.Injective g) (i : Fin k) (hai : g i ≠ a) (hn : ∀ q, f q ≠ g i) :
    ∀ q, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f g)) q =
      (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f g)) (Fin.natAdd (1+1) (Fin.natAdd j i)) →
      q = Fin.natAdd (1+1) (Fin.natAdd j i) := by
  intro q hq
  induction q using Fin.addCases with
  | left q =>
    simp only [Fin.append_left,Fin.append_right] at hq
    exact (hai hq.symm).elim
  | right q =>
    simp only [Fin.append_right] at hq
    exact congrArg (Fin.natAdd (1+1)) (append_right_unique f g hg i hn q (by simpa using hq))

theorem marked_kernel_right_singleton_zero {j k : ℕ}
    (W : 𝓢((Fin ((1+1)+(j+k)) → ℝ), ℂ)) (a : ℤ) (f : Fin j → ℤ) (g : Fin k → ℤ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfa : ∀ i, f i ≠ a) (hga : ∀ i, g i ≠ a) (i : Fin k) (hn : ∀ q, f q ≠ g i)
    (hzero : ∀ v : Fin ((1+1)+(j+k)) → ℝ, (∀ q, 0 ≤ v q) →
      v (Fin.natAdd (1+1) (Fin.natAdd j i)) = 0 →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.natAdd (1+1) (Fin.natAdd j i)) : ℂ))) = 0) :
    (∫ y, W y * repeatedCoordinateKernel
      (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f g)) y) = 0 := by
  apply repeated_kernel_singleton_zero W _ _ (marked_append_right_unique a f g hg i (hga i) hn)
  · exact marked_shift_block_card_le_two a f g hf hg hfa hga
  · exact hzero

/-- Unequal reduced subsets have vanishing kernel once the Fourier face
cancellations for their coordinates are established. -/
theorem marked_unequal_subsets_kernel_zero {j k : ℕ}
    (W : 𝓢((Fin ((1+1)+(j+k)) → ℝ), ℂ)) (a : ℤ)
    (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k)
    (haS : a ∉ S) (haT : a ∉ T) (hne : S ≠ T)
    (hl : ∀ (v : Fin ((1+1)+(j+k)) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) →
      v (Fin.natAdd (1+1) (Fin.castAdd k i)) = 0 →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.natAdd (1+1) (Fin.castAdd k i)) : ℂ))) = 0)
    (hr : ∀ (v : Fin ((1+1)+(j+k)) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) →
      v (Fin.natAdd (1+1) (Fin.natAdd j i)) = 0 →
      (∫ y, (coordinateModulation v y * W y) *
        (1 + Complex.I * (y (Fin.natAdd (1+1) (Fin.natAdd j i)) : ℂ))) = 0) :
    (∫ y, W y * repeatedCoordinateKernel
      (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) y) = 0 := by
  classical
  have hf : ∀ i, S.orderEmbOfFin hs i ≠ a := by
    intro i hi; apply haS; rw [← hi]; exact S.orderEmbOfFin_mem hs i
  have hg : ∀ i, T.orderEmbOfFin ht i ≠ a := by
    intro i hi; apply haT; rw [← hi]; exact T.orderEmbOfFin_mem ht i
  by_cases hsub : S ⊆ T
  · have hnot : ¬ T ⊆ S := fun h => hne (Finset.Subset.antisymm hsub h)
    obtain ⟨b,hbT,hbS⟩ := Finset.not_subset.mp hnot
    have hrange : b ∈ Set.range (T.orderEmbOfFin ht) := by
      rw [Finset.range_orderEmbOfFin]; exact hbT
    obtain ⟨i,hi⟩ := hrange
    apply marked_kernel_right_singleton_zero W a (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
      (S.orderEmbOfFin hs).injective (T.orderEmbOfFin ht).injective hf hg i
    · intro q heq
      apply hbS; rw [← hi, ← heq]; exact S.orderEmbOfFin_mem hs q
    · exact fun v hv hvi => hr v i hv hvi
  · obtain ⟨b,hbS,hbT⟩ := Finset.not_subset.mp hsub
    have hrange : b ∈ Set.range (S.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]; exact hbS
    obtain ⟨i,hi⟩ := hrange
    apply marked_kernel_left_singleton_zero W a (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)
      (S.orderEmbOfFin hs).injective (T.orderEmbOfFin ht).injective hf hg i
    · intro q heq
      apply hbT; rw [← hi, ← heq]; exact T.orderEmbOfFin_mem ht q
    · exact fun v hv hvi => hl v i hv hvi

#print axioms marked_unequal_subsets_kernel_zero
#print axioms marked_kernel_right_singleton_zero
#print axioms marked_append_right_unique
#print axioms marked_kernel_left_singleton_zero
#print axioms marked_append_left_unique
#print axioms marked_shift_block_card_le_two
end PrimeShifts
