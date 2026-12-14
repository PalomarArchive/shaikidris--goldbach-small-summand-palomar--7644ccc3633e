module
public import MomentListBlocks
public import CorrelationKernelGrowth
public import EulerShiftPartition
@[expose] public section
namespace PrimeShifts
open Finset

noncomputable def lightMomentBlockKernel {m : ℕ} (S : Finset (Fin m)) (y : Fin m → ℝ) : ℂ :=
  ∏ U ∈ S.powerset.erase ∅,
    (∑ i ∈ U, (1+Complex.I*(y i:ℂ))) ^ (-((-1:ℤ)^U.card))

theorem light_repeatedCoordinateKernel_grouped {m : ℕ} (h : Fin m → ℤ) (y : Fin m → ℝ) :
    repeatedCoordinateKernel h y =
      ∏ a ∈ shiftValues h, lightMomentBlockKernel (coordinateShiftBlock h a) y := by
  classical
  unfold repeatedCoordinateKernel lightMomentBlockKernel
  change (∏ U ∈ shiftSubsetFamily h, (∑ i ∈ U, (1 + Complex.I * (y i : ℂ))) ^ (-((-1 : ℤ)^U.card))) =
    ∏ a ∈ shiftValues h, ∏ U ∈ shiftBlockFamily h a, (∑ i ∈ U, (1 + Complex.I * (y i : ℂ))) ^ (-((-1 : ℤ)^U.card))
  rw [shiftSubsetFamily_eq_biUnion, Finset.prod_biUnion]
  intro a ha b hb hab
  exact shiftBlockFamily_disjoint h hab

theorem light_nonemptyPowerset_singleton {m : ℕ} (i : Fin m) :
    ({i} : Finset (Fin m)).powerset.erase ∅ = {{i}} := by
  classical
  ext U
  simp only [mem_erase, mem_powerset, mem_singleton, subset_singleton_iff]
  constructor
  · rintro ⟨hn, h | h⟩
    · exact False.elim (hn h)
    · exact h
  · intro h
    subst U
    simp

theorem light_nonemptyPowerset_pair {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    ({i,j} : Finset (Fin m)).powerset.erase ∅ = {{i},{j},{i,j}} := by
  classical
  ext U
  simp only [mem_erase, mem_powerset, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hne, hs⟩
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · right; right
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; simpa only [mem_insert, mem_singleton] using hs hx
      · intro hx; rcases hx with rfl | rfl <;> assumption
    · left
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        have hx' := hs hx
        simp only [mem_insert, mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · rfl
        · exact False.elim (hj hx)
      · rintro rfl; exact hi
    · right; left
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        have hx' := hs hx
        simp only [mem_insert, mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact False.elim (hi hx)
        · rfl
      · rintro rfl; exact hj
    · exfalso
      apply hne
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨x, hx⟩
      have hx' := hs hx
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact hi hx
      · exact hj hx
  · intro h
    rcases h with rfl | rfl | rfl <;> simp [hij, Ne.symm hij]

theorem lightMomentBlockKernel_singleton {m : ℕ} (i : Fin m) (y : Fin m → ℝ) :
    lightMomentBlockKernel {i} y = 1 + Complex.I * (y i : ℂ) := by
  classical
  rw [lightMomentBlockKernel, light_nonemptyPowerset_singleton]
  simp

theorem lightMomentBlockKernel_pair {m : ℕ} (i j : Fin m) (hij : i ≠ j) (y : Fin m → ℝ) :
    lightMomentBlockKernel {i,j} y =
      ((1 + Complex.I * (y i : ℂ)) * (1 + Complex.I * (y j : ℂ))) /
        ((1 + Complex.I * (y i : ℂ)) + (1 + Complex.I * (y j : ℂ))) := by
  classical
  rw [lightMomentBlockKernel, light_nonemptyPowerset_pair i j hij]
  have h1 : ({i} : Finset (Fin m)) ≠ {i,j} := by
    intro he
    have hx := congrArg (fun A : Finset (Fin m) => j ∈ A) he
    simp [hij, Ne.symm hij] at hx
  have h2 : ({j} : Finset (Fin m)) ≠ {i,j} := by
    intro he
    have hx := congrArg (fun A : Finset (Fin m) => i ∈ A) he
    simp [hij, Ne.symm hij] at hx
  rw [Finset.prod_insert (by simp [hij, h1]), Finset.prod_insert (by simp [h2])]
  simp [hij, Ne.symm hij, div_eq_mul_inv]
  ring

#print axioms light_repeatedCoordinateKernel_grouped
#print axioms lightMomentBlockKernel_pair
end PrimeShifts
