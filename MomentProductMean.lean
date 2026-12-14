module
public import MomentSquareMean
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory

/-- One coordinate's first moment against the product of squared weights. -/
theorem squared_density_product_coordinate_moment (j : ℕ) (w : ℝ → ℝ) (k : Fin j) :
    (∫ t : Fin j → ℝ, t k * ∏ i, (w (t i))^2) =
      (∫ u : ℝ, u * (w u)^2) * (∫ u : ℝ, (w u)^2)^(j-1) := by
  classical
  let f : Fin j → ℝ → ℝ := fun i u => if i=k then u*(w u)^2 else (w u)^2
  have heq : (fun t : Fin j → ℝ => t k * ∏ i, (w (t i))^2) =
      (fun t => ∏ i, f i (t i)) := by
    ext t
    dsimp [f]
    calc
      _ = (∏ i : Fin j, (if i=k then t i else 1)) * ∏ i, (w (t i))^2 := by
        rw [Finset.prod_ite_eq']; simp
      _ = ∏ i : Fin j, (if i=k then t i*(w (t i))^2 else (w (t i))^2) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        split_ifs <;> simp
  rw [heq, integral_fintype_prod_volume_eq_prod]
  have hf : (∏ i : Fin j, ∫ u, f i u) =
      (∫ u, u*(w u)^2) * (∫ u, (w u)^2)^(j-1) := by
    rw [← Finset.mul_prod_erase _ (fun i => ∫ u, f i u) (Finset.mem_univ k)]
    simp only [f, ite_eq_left rfl]
    have heach : ∀ i ∈ (Finset.univ.erase k), (∫ u, (if i=k then u*(w u)^2 else (w u)^2)) = ∫ u, (w u)^2 := by
      intro i hi
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [hne]
    rw [Finset.prod_congr rfl heach, Finset.prod_const]
    simp only [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  exact hf

/-- First moment of the sum of coordinates under the product density. -/
theorem squared_density_product_sum_moment (j : ℕ) (w : ℝ → ℝ)
    (h0 : Integrable (fun u => (w u)^2))
    (h1 : Integrable (fun u => u*(w u)^2)) :
    (∫ t : Fin j → ℝ, (∑ i, t i) * ∏ i, (w (t i))^2) =
      (j:ℝ) * (∫ u : ℝ, u * (w u)^2) * (∫ u : ℝ, (w u)^2)^(j-1) := by
  classical
  have hi (k : Fin j) : Integrable (fun t : Fin j → ℝ => t k * ∏ i, (w (t i))^2) := by
    let f : Fin j → ℝ → ℝ := fun i u => if i=k then u*(w u)^2 else (w u)^2
    have hfi : Integrable (fun t : Fin j → ℝ => ∏ i, f i (t i)) := by
      apply Integrable.fintype_prod
      intro i
      by_cases h : i=k <;> simp [f,h,h0,h1]
    convert hfi using 1
    ext t
    dsimp [f]
    calc
      _ = (∏ i : Fin j, (if i=k then t i else 1)) * ∏ i, (w (t i))^2 := by
        rw [Finset.prod_ite_eq']; simp
      _ = ∏ i : Fin j, (if i=k then t i*(w (t i))^2 else (w (t i))^2) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        split_ifs <;> simp
  have heq : (fun t : Fin j → ℝ => (∑ i, t i) * ∏ i, (w (t i))^2) =
      (fun t => ∑ i, t i * ∏ a, (w (t a))^2) := by
    ext t
    rw [Finset.sum_mul]
  rw [heq, integral_finsetSum _ (fun i _ => hi i)]
  simp only [squared_density_product_coordinate_moment, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

#print axioms squared_density_product_sum_moment
#print axioms squared_density_product_coordinate_moment
end PrimeShifts
