module
public import MomentConcretePairing
@[expose] public section
namespace PrimeShifts
open Finset

/-- Two injective enumerations with the same range differ by a permutation. -/
theorem exists_coordinate_perm_same_range {m : ℕ} {α : Type*}
    (f g : Fin m → α) (hg : Function.Injective g)
    (hr : Set.range f = Set.range g) :
    ∃ σ : Equiv.Perm (Fin m), f ∘ σ = g := by
  classical
  have hex : ∀ i, ∃ k, f k = g i := by
    intro i
    apply (show g i ∈ Set.range f from ?_)
    rw [hr]
    exact Set.mem_range_self i
  choose k hk using hex
  have hinj : Function.Injective k := by
    intro i j hij
    apply hg
    rw [← hk i, ← hk j, hij]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective k ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨σ, ?_⟩
  funext i
  exact hk i

/-- Symmetric tests give the same concrete divisor sum under any injective
coordinate enumerations with the same set of shifts. -/
theorem concreteDivisorSum_eq_of_same_range {m : ℕ} (N n : ℕ)
    (f g : Fin m → ℤ) (hg : Function.Injective g) (hr : Set.range f = Set.range g)
    (A : (Fin m → ℕ) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) (d : Fin m → ℕ), A (d ∘ σ) = A d) :
    concreteDivisorSum N n f A = concreteDivisorSum N n g A := by
  classical
  obtain ⟨σ,hσ⟩ := exists_coordinate_perm_same_range f g hg hr
  have htest : (fun d => A (d ∘ σ.symm)) = A := by
    funext d
    exact hsym σ.symm d
  have hp := compatible_divisor_sum_perm (N := N) σ f n A
  rw [htest, hσ] at hp
  exact hp.symm

/-- The canonical increasing order and the order obtained by appending the
marked shift have equal weights for every symmetric test. -/
theorem appended_weight_eq_canonical (T : Finset ℤ) (a : ℤ) (ha : a ∉ T)
    (N n : ℕ) (A : (Fin (T.card+1) → ℕ) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (T.card+1))) (d : Fin (T.card+1) → ℕ),
      A (d ∘ σ) = A d) :
    let hc : (insert a T).card = T.card+1 := Finset.card_insert_of_notMem ha
    concreteDivisorSum N n ((insert a T).orderEmbOfFin hc) A =
      concreteDivisorSum N n (Fin.snoc (T.orderEmbOfFin rfl) a) A := by
  classical
  let hc : (insert a T).card = T.card+1 := Finset.card_insert_of_notMem ha
  let f : Fin (T.card+1) → ℤ := (insert a T).orderEmbOfFin hc
  let g : Fin (T.card+1) → ℤ := Fin.snoc (T.orderEmbOfFin rfl) a
  have hg : Function.Injective g := by
    apply Fin.snoc_injective_of_injective (T.orderEmbOfFin rfl).injective
    rw [T.range_orderEmbOfFin rfl]
    exact ha
  have hr : Set.range f = Set.range g := by
    dsimp [f,g]
    rw [Fin.range_snoc, T.range_orderEmbOfFin rfl, (insert a T).range_orderEmbOfFin hc]
    simp
  exact concreteDivisorSum_eq_of_same_range N n f g hg hr A hsym

#print axioms exists_coordinate_perm_same_range
#print axioms concreteDivisorSum_eq_of_same_range
#print axioms appended_weight_eq_canonical
end PrimeShifts
