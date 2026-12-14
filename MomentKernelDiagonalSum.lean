module
public import MomentCompleteKernelClassification
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def fixedDimensionKernel (j : ℕ)
    (W : 𝓢((Fin (j+j) → ℝ), ℂ)) (S T : Finset ℤ) : ℂ := by
  classical
  exact if hs : S.card = j then if ht : T.card = j then
    ∫ y, W y * repeatedCoordinateKernel
      (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y
  else 0 else 0

/-- In the actual fixed-dimensional Fourier kernel, the weighted ordered-pair
sum collapses to the diagonal. The coefficient may depend on both subsets. -/
theorem fixed_dimension_kernel_diagonal_sum
    (j : ℕ) (A : Finset (Finset ℤ)) (weight : Finset ℤ → Finset ℤ → ℂ)
    (W : 𝓢((Fin (j+j) → ℝ), ℂ)) (Q : ℂ)
    (hclass : ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
      (∫ y, W y * repeatedCoordinateKernel
        (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) =
      if S = T then Q else 0) :
    (∑ S ∈ A.filter (fun S => S.card = j),
      ∑ T ∈ A.filter (fun T => T.card = j),
        weight S T * fixedDimensionKernel j W S T) =
      (∑ S ∈ A.filter (fun S => S.card = j), weight S S) * Q := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  have hs := (Finset.mem_filter.mp hS).2
  rw [Finset.sum_eq_single S]
  · simp [fixedDimensionKernel, hs, hclass]
  · intro T hT hne
    have ht := (Finset.mem_filter.mp hT).2
    simp [fixedDimensionKernel, hs, ht, hclass, hne.symm]
  · intro hnot
    exact (hnot hS).elim

/-- Pointwise correlation errors aggregate around the actual diagonal main
term. This is a finite estimate; no asymptotic error has been discharged. -/
theorem fixed_dimension_correlation_sum_error
    (j : ℕ) (A : Finset (Finset ℤ))
    (weight corr : Finset ℤ → Finset ℤ → ℂ)
    (err : Finset ℤ → Finset ℤ → ℝ)
    (W : 𝓢((Fin (j+j) → ℝ), ℂ)) (Q : ℂ)
    (hclass : ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
      (∫ y, W y * repeatedCoordinateKernel
        (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) =
      if S = T then Q else 0)
    (herr : ∀ S ∈ A.filter (fun S => S.card = j),
      ∀ T ∈ A.filter (fun T => T.card = j),
      ‖corr S T - weight S T * fixedDimensionKernel j W S T‖ ≤ err S T) :
    ‖(∑ S ∈ A.filter (fun S => S.card = j),
      ∑ T ∈ A.filter (fun T => T.card = j), corr S T) -
      (∑ S ∈ A.filter (fun S => S.card = j), weight S S) * Q‖ ≤
    ∑ S ∈ A.filter (fun S => S.card = j),
      ∑ T ∈ A.filter (fun T => T.card = j), err S T := by
  classical
  rw [← fixed_dimension_kernel_diagonal_sum j A weight W Q hclass]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ S ∈ A.filter (fun S => S.card = j),
      ‖∑ T ∈ A.filter (fun T => T.card = j),
        (corr S T - weight S T * fixedDimensionKernel j W S T)‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ A.filter (fun S => S.card = j),
      ∑ T ∈ A.filter (fun T => T.card = j), err S T := by
      apply Finset.sum_le_sum
      intro S hS
      calc
        _ ≤ ∑ T ∈ A.filter (fun T => T.card = j),
          ‖corr S T - weight S T * fixedDimensionKernel j W S T‖ := norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum (fun T hT => herr S hS T hT)

/-- The real-valued form matches the prime-source correlation estimate,
whose main term is the real part of the complex Fourier expression. -/
theorem fixed_dimension_real_correlation_sum_error
    (j : ℕ) (A : Finset (Finset ℤ))
    (weight : Finset ℤ → Finset ℤ → ℂ)
    (corr err : Finset ℤ → Finset ℤ → ℝ)
    (W : 𝓢((Fin (j+j) → ℝ), ℂ)) (Q : ℝ)
    (hclass : ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
      (∫ y, W y * repeatedCoordinateKernel
        (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) y) =
      if S = T then (Q : ℂ) else 0)
    (herr : ∀ S ∈ A.filter (fun S => S.card = j),
      ∀ T ∈ A.filter (fun T => T.card = j),
      |corr S T - (weight S T * fixedDimensionKernel j W S T).re| ≤ err S T) :
    |(∑ S ∈ A.filter (fun S => S.card = j),
      ∑ T ∈ A.filter (fun T => T.card = j), corr S T) -
      (∑ S ∈ A.filter (fun S => S.card = j), (weight S S).re) * Q| ≤
    ∑ S ∈ A.filter (fun S => S.card = j),
      ∑ T ∈ A.filter (fun T => T.card = j), err S T := by
  classical
  have hmain : (∑ S ∈ A.filter (fun S => S.card = j),
      ∑ T ∈ A.filter (fun T => T.card = j),
        (weight S T * fixedDimensionKernel j W S T).re) =
      (∑ S ∈ A.filter (fun S => S.card = j), (weight S S).re) * Q := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S hS
    have hs := (Finset.mem_filter.mp hS).2
    rw [Finset.sum_eq_single S]
    · simp [fixedDimensionKernel, hs, hclass, Complex.mul_re]
    · intro T hT hne
      have ht := (Finset.mem_filter.mp hT).2
      simp [fixedDimensionKernel, hs, ht, hclass, hne.symm]
    · intro hnot
      exact (hnot hS).elim
  rw [← hmain]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ S ∈ A.filter (fun S => S.card = j),
      |∑ T ∈ A.filter (fun T => T.card = j),
        (corr S T - (weight S T * fixedDimensionKernel j W S T).re)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ A.filter (fun S => S.card = j),
      ∑ T ∈ A.filter (fun T => T.card = j), err S T := by
      apply Finset.sum_le_sum
      intro S hS
      calc
        _ ≤ ∑ T ∈ A.filter (fun T => T.card = j),
          |corr S T - (weight S T * fixedDimensionKernel j W S T).re| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum (fun T hT => herr S hS T hT)

#print axioms fixed_dimension_kernel_diagonal_sum
#print axioms fixed_dimension_correlation_sum_error
#print axioms fixed_dimension_real_correlation_sum_error
end PrimeShifts
