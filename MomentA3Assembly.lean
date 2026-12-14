module
public import MomentSubsetAverage
@[expose] public section
namespace PrimeShifts
open Finset

/-- The A.3 singular-series subset sum with a uniform relative error,
before specializing the cutoff to a function of the scale. -/
theorem singular_subset_average_uniform (j : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Finset ℤ) (D : ℤ) (K : ℕ) (L : ℝ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K → 0 < L →
      let W := ∏ p ∈ primeCutoff K, p
      let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
      let b := d/L
      let F : Finset ℤ → ℂ := fun S => if hc : S.card = j then
        ((L:ℂ)^j)⁻¹ * (∏' p : ℕ, singularPrimeFactor j (S.orderEmbOfFin hc) p) else 0
      ‖(∑ S ∈ J.powersetCard j, F S) - (reducedClassCoefficient J W j b : ℂ)‖ ≤
        (C / Real.log K) * reducedClassCoefficient J W j b := by
  classical
  obtain ⟨C,hC,htail⟩ := subset_singular_series_uniform_tail j A hA
  refine ⟨C,hC,?_⟩
  intro J D K L hnz hD hbound hK hscale hL
  let W := ∏ p ∈ primeCutoff K, p
  let d : ℝ := ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)
  let b := d/L
  let F : Finset ℤ → ℂ := fun S => if hc : S.card = j then
    ((L:ℂ)^j)⁻¹ * (∏' p : ℕ, singularPrimeFactor j (S.orderEmbOfFin hc) p) else 0
  change ‖(∑ S ∈ J.powersetCard j, F S) - (reducedClassCoefficient J W j b : ℂ)‖ ≤ _
  apply reduced_subset_relative_error_sum J W j b (C / Real.log K) F
  intro S hS
  have hc := (Finset.mem_powersetCard.mp hS).2
  have hsub := (Finset.mem_powersetCard.mp hS).1
  obtain ⟨e,he,heq⟩ := htail S hc D K (fun a ha => hnz a (hsub ha)) hD
    (fun a ha => hbound a (hsub ha)) hK hscale
  let w : ℝ := b^j * ((reducedShiftClasses W).filter
    (fun x => ∀ a ∈ S, shiftGoodInClass W x a)).card / (W.totient:ℝ)
  have hd : 0 ≤ d := by
    dsimp [d]
    apply Finset.prod_nonneg
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpp.one_le
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp1)
  have hw : 0 ≤ w := by dsimp [w,b]; positivity
  have hdc : (d:ℂ) = ∏ p ∈ primeCutoff K, (p:ℂ)/((p:ℂ)-1) := by
    simp [d]
  have hid : F S = (w:ℂ)*(1+e) := by
    simp only [F, dif_pos hc]
    dsimp only at heq
    rw [heq]
    dsimp [w,b]
    push_cast
    rw [hdc, div_pow]
    ring
  change ‖F S - (w:ℂ)‖ ≤ (C / Real.log K) * w
  rw [hid]
  have hrew : (w:ℂ)*(1+e) - (w:ℂ) = (w:ℂ)*e := by ring
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left he hw).trans_eq (mul_comm _ _)

#print axioms singular_subset_average_uniform
end PrimeShifts
