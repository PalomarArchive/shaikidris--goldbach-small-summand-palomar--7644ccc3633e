module
public import EulerDiscriminantSize
@[expose] public section

namespace PrimeShifts
open Finset

/-- A product of unit-disk values is Lipschitz in its coordinates, with
constant at most the number of factors. -/
theorem unit_product_lipschitz {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b : ι → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ i ∈ S, ‖b i‖ ≤ 1)
    (hab : ∀ i ∈ S, ‖a i - b i‖ ≤ d) :
    ‖(∏ i ∈ S, a i) - ∏ i ∈ S, b i‖ ≤ S.card * d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have haS : ∀ j ∈ S, ‖a j‖ ≤ 1 := fun j hj => ha j (mem_insert_of_mem hj)
    have hbS : ∀ j ∈ S, ‖b j‖ ≤ 1 := fun j hj => hb j (mem_insert_of_mem hj)
    have habS : ∀ j ∈ S, ‖a j - b j‖ ≤ d := fun j hj => hab j (mem_insert_of_mem hj)
    have hind := ih haS hbS habS
    have hB : ‖∏ j ∈ S, b j‖ ≤ 1 := by
      rw [Complex.norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hbS
    have haI := ha i (mem_insert_self i S)
    have habI := hab i (mem_insert_self i S)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hid : a i * (∏ j ∈ S, a j) - b i * (∏ j ∈ S, b j) =
        a i * ((∏ j ∈ S, a j) - ∏ j ∈ S, b j) +
          (a i - b i) * (∏ j ∈ S, b j) := by ring
    rw [hid]
    calc
      _ ≤ ‖a i * ((∏ j ∈ S, a j) - ∏ j ∈ S, b j)‖ +
          ‖(a i - b i) * (∏ j ∈ S, b j)‖ := norm_add_le _ _
      _ = ‖a i‖ * ‖(∏ j ∈ S, a j) - ∏ j ∈ S, b j‖ +
          ‖a i - b i‖ * ‖∏ j ∈ S, b j‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * (S.card * d) + d * 1 := by
        gcongr
      _ = ((S.card + 1 : ℕ) : ℝ) * d := by push_cast; ring

/-- A nonempty product of factors of norm at most r ≤ 1 has norm at most r. -/
theorem norm_nonempty_product_le_radius {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hS : S.Nonempty) (hb : ∀ i ∈ S, ‖b i‖ ≤ r) :
    ‖∏ i ∈ S, b i‖ ≤ r := by
  classical
  obtain ⟨j, hj⟩ := hS
  rw [Complex.norm_prod, ← Finset.mul_prod_erase S (fun i => ‖b i‖) hj]
  have he : (∏ i ∈ S.erase j, ‖b i‖) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i hi
    exact (hb i (Finset.mem_of_mem_erase hi)).trans hr1
  calc
    _ ≤ r * 1 := mul_le_mul (hb j hj) he
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hr
    _ = _ := mul_one r

/-- A product of at least two small factors gains an extra radius in its
variation. This is the quadratic gain needed for the good-prime estimate. -/
theorem small_product_lipschitz {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b : ι → ℂ) (r d : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hd : 0 ≤ d)
    (hcard : 2 ≤ S.card)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ r) (hb : ∀ i ∈ S, ‖b i‖ ≤ r)
    (hab : ∀ i ∈ S, ‖a i - b i‖ ≤ d) :
    ‖(∏ i ∈ S, a i) - ∏ i ∈ S, b i‖ ≤ S.card * d * r := by
  classical
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hS
  let T := S.erase i
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [T]
    rw [Finset.card_erase_of_mem hi]
    omega
  have haT : ∀ j ∈ T, ‖a j‖ ≤ 1 := fun j hj => (ha j (Finset.mem_of_mem_erase hj)).trans hr1
  have hbT : ∀ j ∈ T, ‖b j‖ ≤ 1 := fun j hj => (hb j (Finset.mem_of_mem_erase hj)).trans hr1
  have habT : ∀ j ∈ T, ‖a j - b j‖ ≤ d := fun j hj => hab j (Finset.mem_of_mem_erase hj)
  have hdiff := unit_product_lipschitz T a b d hd haT hbT habT
  have hB := norm_nonempty_product_le_radius T b r hr hr1 hT
    (fun j hj => hb j (Finset.mem_of_mem_erase hj))
  have haI := ha i hi
  have habI := hab i hi
  rw [← Finset.mul_prod_erase S a hi, ← Finset.mul_prod_erase S b hi]
  change ‖a i * (∏ j ∈ T, a j) - b i * (∏ j ∈ T, b j)‖ ≤ _
  have hid : a i * (∏ j ∈ T, a j) - b i * (∏ j ∈ T, b j) =
      a i * ((∏ j ∈ T, a j) - ∏ j ∈ T, b j) +
        (a i - b i) * (∏ j ∈ T, b j) := by ring
  rw [hid]
  have hcardeq : T.card + 1 = S.card := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hi]
    omega
  calc
    _ ≤ ‖a i * ((∏ j ∈ T, a j) - ∏ j ∈ T, b j)‖ +
        ‖(a i - b i) * (∏ j ∈ T, b j)‖ := norm_add_le _ _
    _ = ‖a i‖ * ‖(∏ j ∈ T, a j) - ∏ j ∈ T, b j‖ +
        ‖a i - b i‖ * ‖∏ j ∈ T, b j‖ := by rw [norm_mul, norm_mul]
    _ ≤ r * (T.card * d) + d * r := by gcongr
    _ = (S.card : ℝ) * d * r := by
      have hc : (T.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcardeq
      rw [← hc]
      ring

#print axioms norm_nonempty_product_le_radius
#print axioms small_product_lipschitz
#print axioms unit_product_lipschitz
end PrimeShifts
