module
public import MomentFourthSingularGrouping
public import MomentClassBound
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap

/-- The full complex Fourier main term for a shift list. -/
noncomputable def fourierCorrelationMain {m : ℕ}
    (W : 𝓢((Fin m → ℝ), ℂ)) (h : Fin m → ℤ) (L : ℝ) : ℂ :=
  ((L:ℂ)^(-((shiftValues h).card:ℤ)) * (∏' p : ℕ, singularPrimeFactor m h p)) *
    ∫ y, W y * repeatedCoordinateKernel h y

/-- Sum of fourth-moment Fourier main terms at fixed union size, controlled
by the reduced-class coefficient uniformly in the overlap pattern. -/
theorem fourier_four_subset_main_sum_bound {m : ℕ}
    (W₀ : 𝓢((Fin m → ℝ), ℂ)) (t : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ)
      (Q : Finset ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)))
      (h : ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) → Fin m → ℤ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      Q ⊆ fourSubsetUnionSize J t →
      (∀ p ∈ Q, shiftValues (h p) = fourSubsetUnion p) →
      let W := ∏ p ∈ primeCutoff K, p
      let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
      let b := d/L
      ‖∑ p ∈ Q, fourierCorrelationMain W₀ (h p) L‖ ≤
        B * (16:ℝ)^t * ((1+C/Real.log K) * reducedClassCoefficient J W t b) := by
  classical
  obtain ⟨B,hB,hkernel⟩ := four_block_main_term_uniform_bound W₀
  obtain ⟨C,hC,hsingular⟩ := four_subset_singular_weight_sum_bound t A hA
  refine ⟨B,C,hB,hC,?_⟩
  intro J D K L Q h hnz hD hbound hK hscale hL hQ hshift
  let f : Finset ℤ → ℝ := fun S => if hc : S.card = t then
    ‖((L:ℂ)^t)⁻¹ * (∏' q : ℕ, singularPrimeFactor t (S.orderEmbOfFin hc) q)‖ else 0
  have hf : ∀ S, 0 ≤ f S := by
    intro S
    dsimp [f]
    split_ifs <;> positivity
  have hpoint : ∀ p ∈ Q, ‖fourierCorrelationMain W₀ (h p) L‖ ≤ B * f (fourSubsetUnion p) := by
    intro p hp
    let S := fourSubsetUnion p
    have hc : S.card = t := (Finset.mem_filter.mp (hQ hp)).2
    have hval : shiftValues (h p) = S := hshift p hp
    have hcanon : shiftValues (S.orderEmbOfFin hc) = S := S.image_orderEmbOfFin_univ hc
    have hser := singular_series_of_equal_shiftValues (h p) (S.orderEmbOfFin hc) (hval.trans hcanon.symm)
    have hh := hkernel (h p) L
    dsimp only [fourierCorrelationMain]
    rw [hval,hc,hser] at hh
    simp only [zpow_neg,zpow_natCast,← norm_mul] at hh
    have hf' : f S = ‖((L:ℂ)^t)⁻¹ * (∏' q : ℕ, singularPrimeFactor t (S.orderEmbOfFin hc) q)‖ := by
      simp only [f,dite_eq_left hc]
    rw [hf',hval,hc,hser]
    simp only [zpow_neg,zpow_natCast]
    simpa only [mul_comm] using hh
  have hboundf := hsingular J D K L hnz hD hbound hK hscale hL
  dsimp only at hboundf ⊢
  calc
    _ ≤ ∑ p ∈ Q, ‖fourierCorrelationMain W₀ (h p) L‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Q, B * f (fourSubsetUnion p) := Finset.sum_le_sum hpoint
    _ = B * ∑ p ∈ Q, f (fourSubsetUnion p) := by rw [Finset.mul_sum]
    _ ≤ B * ∑ p ∈ fourSubsetUnionSize J t, f (fourSubsetUnion p) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact Finset.sum_le_sum_of_subset_of_nonneg hQ (fun p hp hn => hf _)
    _ ≤ B * ((16:ℝ)^t * ((1+C/Real.log K) * _)) :=
      mul_le_mul_of_nonneg_left hboundf hB
    _ = _ := by ring

/-- With a bounded class-size parameter, the fixed-union main-term sum is
bounded by a constant depending only on the dimension and cutoff. -/
theorem fourier_four_subset_main_sum_factorial_bound {m : ℕ}
    (W₀ : 𝓢((Fin m → ℝ), ℂ)) (t : ℕ) (A C₀ : ℝ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ)
      (Q : Finset ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)))
      (h : ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) → Fin m → ℤ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      Q ⊆ fourSubsetUnionSize J t →
      (∀ p ∈ Q, shiftValues (h p) = fourSubsetUnion p) →
      ‖∑ p ∈ Q, fourierCorrelationMain W₀ (h p) L‖ ≤
        B * (16:ℝ)^t * ((1+C) * (C₀^t / (Nat.factorial t:ℝ))) := by
  obtain ⟨B,C,hB,hC,hmain⟩ := fourier_four_subset_main_sum_bound W₀ t A hA
  refine ⟨B,C,hB,hC,?_⟩
  intro J D K L Q h hnz hD hbound hK hlog hscale hL hsize hQ hshift
  have hh := hmain J D K L Q h hnz hD hbound hK hscale hL hQ hshift
  dsimp only at hh
  have hcoeff := moment_class_coefficient_size_bound J K t L C₀ hL hsize
  have hratio : C / Real.log K ≤ C := by
    exact (div_le_self hC (by linarith))
  have hfactor : 0 ≤ 1+C/Real.log K := by positivity
  have hcoeff' : 0 ≤ reducedClassCoefficient J (∏ p ∈ primeCutoff K, p) t
      ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ∧
      reducedClassCoefficient J (∏ p ∈ primeCutoff K, p) t
      ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀^t/(Nat.factorial t:ℝ) := hcoeff
  have hmul := mul_le_mul hratio hcoeff'.2 hcoeff'.1 hC
  have hstep : (1+C/Real.log K) * reducedClassCoefficient J (∏ p ∈ primeCutoff K, p) t
      ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤
      (1+C)*(C₀^t/(Nat.factorial t:ℝ)) := by nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_left hstep (by positivity))

/-- All Fourier main terms with bounded union size have one uniform bound,
for any finite collection of four-subset patterns. -/
theorem fourier_four_subset_main_sum_uniform_bound {m : ℕ}
    (W₀ : 𝓢((Fin m → ℝ), ℂ)) (Kmax : ℕ) (A C₀ : ℝ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ)
      (Q : Finset ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)))
      (h : ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) → Fin m → ℤ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      Q ⊆ (J.powerset.product J.powerset).product (J.powerset.product J.powerset) →
      (∀ p ∈ Q, (fourSubsetUnion p).card ≤ Kmax) →
      (∀ p ∈ Q, shiftValues (h p) = fourSubsetUnion p) →
      ‖∑ p ∈ Q, fourierCorrelationMain W₀ (h p) L‖ ≤ H := by
  classical
  have hex : ∀ t : ℕ, ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ)
      (Q : Finset ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)))
      (h : ((Finset ℤ × Finset ℤ) × (Finset ℤ × Finset ℤ)) → Fin m → ℤ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      Q ⊆ fourSubsetUnionSize J t →
      (∀ p ∈ Q, shiftValues (h p) = fourSubsetUnion p) →
      ‖∑ p ∈ Q, fourierCorrelationMain W₀ (h p) L‖ ≤
        B * (16:ℝ)^t * ((1+C) * (C₀^t / (Nat.factorial t:ℝ))) :=
    fun t => fourier_four_subset_main_sum_factorial_bound W₀ t A C₀ hA hC₀
  choose B C hB hC hbound using hex
  let H : ℝ := ∑ t ∈ Finset.range (Kmax+1), B t * (16:ℝ)^t *
    ((1+C t) * (C₀^t / (Nat.factorial t:ℝ)))
  have hH : 0 ≤ H := by
    dsimp [H]
    apply Finset.sum_nonneg
    intro t ht
    have := hB t
    have := hC t
    positivity
  refine ⟨H,hH,?_⟩
  intro J D K L Q h hnz hD hsh hK hlog hscale hL hsize hQ hmax hvalues
  have hmap : ∀ p ∈ Q, (fourSubsetUnion p).card ∈ Finset.range (Kmax+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax p hp))
  have heq := Finset.sum_fiberwise_of_maps_to hmap (fun p => fourierCorrelationMain W₀ (h p) L)
  rw [← heq]
  calc
    _ ≤ ∑ t ∈ Finset.range (Kmax+1), ‖∑ p ∈ Q.filter (fun p => (fourSubsetUnion p).card = t), fourierCorrelationMain W₀ (h p) L‖ := norm_sum_le _ _
    _ ≤ H := by
      dsimp [H]
      apply Finset.sum_le_sum
      intro t ht
      apply hbound t J D K L (Q.filter (fun p => (fourSubsetUnion p).card = t)) h hnz hD hsh hK hlog hscale hL hsize
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hQ hp'.1,hp'.2⟩
      · intro p hp
        exact hvalues p (Finset.mem_filter.mp hp).1

#print axioms fourier_four_subset_main_sum_uniform_bound

#print axioms fourier_four_subset_main_sum_factorial_bound

#print axioms fourier_four_subset_main_sum_bound
end PrimeShifts
