module
public import MomentSingularFinite
public import EulerPrimorialCoefficient
@[expose] public section
namespace PrimeShifts
open Finset

/-- Split the complete singular series at a prime cutoff without dividing by
any finite factor. This preserves the case in which a local factor is zero. -/
theorem singular_series_split_at_cutoff {m : ℕ} (h : Fin m → ℤ)
    (K : ℕ) (hshift : ∀ i, h i ≠ 0) :
    (∏' p : ℕ, singularPrimeFactor m h p) =
      (∏ p ∈ primeCutoff K, singularPrimeFactor m h p) *
      (∏' p : ℕ, singularTailFactor m h K p) := by
  classical
  let S := primeCutoff K
  let f : ℕ → ℂ := fun p => if p ∈ S then singularPrimeFactor m h p else 1
  let g : ℕ → ℂ := fun p => if p ∈ S then 1 else singularPrimeFactor m h p
  have hf : Multipliable f := by
    apply multipliable_of_hasFiniteMulSupport
    apply (Finset.finite_toSet S).subset
    intro p hp
    by_contra hn
    change f p ≠ 1 at hp
    change p ∉ S at hn
    simp [f, hn] at hp
  have hsum : Summable (fun p => ‖singularPrimeFactor m h p - 1‖) := by
    rw [← paperPrimeFactor_zero_eq_singular]
    exact paperPrimeFactor_summable_deviation m h (fun _ => 0) hshift (by simp)
  have hg : Multipliable g :=
    multipliable_finite_override (singularPrimeFactor m h) (fun _ => 1) S hsum
  have heq : singularPrimeFactor m h = fun p => f p * g p := by
    funext p
    by_cases hp : p ∈ S <;> simp [f, g, hp]
  have hfprod : (∏' p, f p) = ∏ p ∈ S, singularPrimeFactor m h p := by
    rw [tprod_eq_prod (s := S)]
    · apply Finset.prod_congr rfl
      intro p hp
      simp [f, hp]
    · intro p hp
      simp [f, hp]
  have hgtail : g = singularTailFactor m h K := by
    funext p
    by_cases hp : p.Prime
    · by_cases hk : p ≤ K <;> simp [g, S, primeCutoff, singularTailFactor, hp, hk]
    · by_cases hk : p ≤ K <;> simp [g, S, primeCutoff, singularTailFactor, singularPrimeFactor, hp, hk]
  conv_lhs => rw [heq]
  rw [hf.tprod_mul hg, hfprod, hgtail]

/-- The normalized reduced-class probability is the full singular series
up to the same uniform tail already established for bounded shifts. -/
theorem singular_series_reduced_class_uniform_tail (m : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      (∀ i, h i ≠ 0) → 1 ≤ D → (∀ i, |h i| ≤ D) → 3 ≤ K →
      Real.log (2*(D:ℝ)) ≤ A*K →
      ∃ e : ℂ, ‖e‖ ≤ C / Real.log K ∧
        let S := primeCutoff K
        let W := ∏ p ∈ S, p
        (∏' p : ℕ, singularPrimeFactor m h p) =
          (((((reducedShiftClasses W).filter
            (fun x => ∀ i, shiftGoodInClass W x (h i))).card : ℂ) / (W.totient : ℂ)) *
            (∏ p ∈ S, (p:ℂ) / ((p:ℂ)-1)) ^ ((shiftValues h).card)) * (1+e) := by
  classical
  obtain ⟨C,hC,htail⟩ := singular_tail_product_reciprocal_log m A hA
  refine ⟨C,hC,?_⟩
  intro h D K hs hD hh hK hscale
  let e : ℂ := (∏' p : ℕ, singularTailFactor m h K p) - 1
  refine ⟨e, htail h D K hs hD hh hK hscale, ?_⟩
  have hp : ∀ p ∈ primeCutoff K, p.Prime := by
    intro p hmem
    exact (Finset.mem_filter.mp hmem).2
  rw [singular_series_split_at_cutoff h K hs,
    finite_singular_product_eq_reduced_probability h (primeCutoff K) hp]
  dsimp [e]
  ring

#print axioms singular_series_split_at_cutoff
#print axioms singular_series_reduced_class_uniform_tail
end PrimeShifts
