module
public import Goldbach.IntegerEulerInfinite
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

noncomputable def integerFiniteDivisorDensitySum {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (K : ℕ) : ℂ := by
  classical
  let P := (Finset.range K).filter Nat.Prime
  exact ∑ d ∈ primeSupportedTuples (m := m) P,
    ((∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
      ((d i : ℂ)^(-s i))) * (integerTupleDensity h d : ℂ))

theorem integerDivisorFourierTerm_tsum_eq_euler {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 < σ)
    (hs : ∀ i, σ ≤ (s i).re) :
    (∑' d : Fin m → ℕ, integerDivisorFourierTerm h s d) =
      ∏' p : ℕ, integerDensityFactor m h s p := by
  classical
  let cut : ℕ → Finset (Fin m → ℕ) := fun K =>
    primeSupportedTuples (m := m) ((Finset.range K).filter Nat.Prime)
  let f : (Fin m → ℕ) → ℂ := integerDivisorFourierTerm h s
  let trunc : ℕ → (Fin m → ℕ) → ℂ := fun K d => if d ∈ cut K then f d else 0
  have habs : Summable (fun d => ‖f d‖) := integerDivisorFourierTerm_summable_norm h s σ hσ hs
  have hpoint (d : Fin m → ℕ) : Tendsto (fun K => trunc K d) atTop (𝓝 (f d)) := by
    by_cases hd : ∀ i, Squarefree (d i)
    · let S : Finset ℕ := Finset.univ.biUnion (fun i : Fin m => (d i).primeFactors)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (S.sup id + 1)] with K hK
      have hP (p : ℕ) (hp : p ∈ (Finset.range K).filter Nat.Prime) : p.Prime :=
        (Finset.mem_filter.mp hp).2
      have hmem : d ∈ cut K := by
        apply (mem_primeSupportedTuples_iff _ hP d).mpr
        intro i
        refine ⟨hd i, ?_⟩
        intro p hp
        have hpS : p ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
        have hlt : p < K := lt_of_le_of_lt (Finset.le_sup (f := id) hpS) (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Nat.mem_primeFactors.mp hp).1⟩
      simp [trunc, hmem]
    · have hz : f d = 0 := integerDivisorFourierTerm_eq_zero_of_not_squarefree h s d hd
      have heq : (fun K => trunc K d) = fun _ => (0:ℂ) := by
        funext K
        simp [trunc, hz]
      rw [heq, hz]
      exact tendsto_const_nhds
  have hbound : ∀ᶠ K : ℕ in atTop, ∀ d, ‖trunc K d‖ ≤ ‖f d‖ := by
    filter_upwards with K
    intro d
    by_cases hd : d ∈ cut K <;> simp [trunc, hd]
  have hdom := tendsto_tsum_of_dominated_convergence habs hpoint hbound
  have hfinite (K : ℕ) : (∑' d, trunc K d) = integerFiniteDivisorDensitySum h s K := by
    rw [tsum_eq_sum (s := cut K)]
    · simp [trunc, cut, integerFiniteDivisorDensitySum, f, integerDivisorFourierTerm]
    · intro d hd
      simp [trunc, hd]
  have hsum : Tendsto (integerFiniteDivisorDensitySum h s) atTop (𝓝 (∑' d, f d)) := by
    apply hdom.congr'
    filter_upwards with K
    exact hfinite K
  have hhas := (integerDensityFactor_multipliable h s σ hσ hs).hasProd
  have heuler : Tendsto (integerFiniteDivisorDensitySum h s) atTop
      (𝓝 (∏' p : ℕ, integerDensityFactor m h s p)) := by
    rw [hhas.tprod_eq]
    have hprod := hhas.tendsto_prod_nat
    apply hprod.congr'
    filter_upwards with K
    let P := (Finset.range K).filter Nat.Prime
    have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
    have hfinite := integerFiniteEulerProduct_eq_divisorTuples h P hP s
    have hfinite' : (∏ p : {p // p ∈ P}, integerSourceFactor m h p.1 s) =
        integerFiniteDivisorDensitySum h s K := hfinite
    rw [← hfinite']
    rw [Finset.prod_coe_sort P (fun p : ℕ => integerSourceFactor m h p s)]
    dsimp only [P]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hprime : p.Prime <;> simp [integerDensityFactor, hprime]
  exact tendsto_nhds_unique hsum heuler

#print axioms integerDivisorFourierTerm_tsum_eq_euler
end GoldbachEvenClasses
