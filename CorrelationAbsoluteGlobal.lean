module
public import CorrelationAbsoluteLocal
public import Mathlib.Analysis.Normed.Group.Tannery
@[expose] public section

namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- One Fourier-weighted term of the actual divisor-density expansion. -/
noncomputable def divisorFourierTerm {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (d : Fin m → ℕ) : ℂ :=
  (∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) * ((d i : ℂ)^(-s i))) *
    (primeTupleDensity h d : ℂ)

/-- The sum of absolute divisor-density terms over a finite prime-support
set is exactly the product of the absolute local sums. -/
theorem finiteDivisorAbsoluteSum_eq_product {m : ℕ} (h : Fin m → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (s : Fin m → ℂ) :
    (∑ d ∈ primeSupportedTuples (m := m) P, ‖divisorFourierTerm h s d‖) =
      ∏ p : {p // p ∈ P}, primeLocalAbsoluteSum h p.1 s := by
  classical
  let weight := fun (p : {p // p ∈ P}) (B : Finset (Fin m)) =>
    (-1 : ℂ)^B.card * ((p.1:ℝ):ℂ)^(-(∑ i ∈ B, s i))
  let density := fun (p : {p // p ∈ P}) (B : Finset (Fin m)) =>
    (primeTupleDensity h (primeDivisorTuple p.1 B) : ℂ)
  have hlocal (p : {p // p ∈ P}) : primeLocalAbsoluteSum h p.1 s =
      ∑ B : Finset (Fin m), ‖weight p B * density p B‖ := by
    simp [primeLocalAbsoluteSum, weight, density]
  simp_rw [hlocal]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  unfold primeSupportedTuples
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro choice _
    rw [← Complex.norm_prod]
    congr 1
    unfold divisorFourierTerm
    conv_rhs => rw [Finset.prod_mul_distrib]
    congr 1
    · let ext := extendPrimeChoice P choice
      have hsort : (∏ p : {p // p ∈ P}, weight p (choice p)) =
          ∏ p ∈ P, ((-1 : ℂ)^(ext p).card * ((p:ℝ):ℂ)^(-(∑ i ∈ ext p, s i))) := by
        rw [← Finset.prod_coe_sort P (fun p : ℕ =>
          (-1 : ℂ)^(ext p).card * ((p:ℝ):ℂ)^(-(∑ i ∈ ext p, s i)))]
        apply Finset.prod_congr rfl
        intro p hp
        simp [weight, ext, extendPrimeChoice, p.2]
      rw [hsort]
      exact (primeChoiceTuple_weight P hP ext s).symm
    · have hd := primeTupleDensity_primeChoiceTuple h P (extendPrimeChoice P choice) hP
      rw [hd]
      push_cast
      rw [← Finset.prod_attach P]
      apply Finset.prod_congr rfl
      intro p hp
      simp [density, extendPrimeChoice, p.2]
  · intro a ha b hb heq
    exact primeChoiceTuple_injective P hP heq

/-- The full divisor-density expansion is absolutely summable whenever the
real parts of all Fourier exponents are uniformly positive. -/
theorem divisorFourierTerm_summable_norm {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 < σ)
    (hs : ∀ i, σ ≤ (s i).re) :
    Summable (fun d : Fin m → ℕ => ‖divisorFourierTerm h s d‖) := by
  classical
  let C : ℝ := Real.exp ((2:ℝ)^(m+1) * ∑' n : ℕ, 1 / (n:ℝ)^(1+σ))
  apply summable_of_sum_le (fun _ => norm_nonneg _) (c := C)
  intro T
  let P : Finset ℕ := T.biUnion (fun d => Finset.univ.biUnion (fun i => (d i).primeFactors))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨d, hdT, hpd⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpd
    exact (Nat.mem_primeFactors.mp hpi).1
  let T' := T.filter (fun d => ∀ i, Squarefree (d i))
  have hsub : T' ⊆ primeSupportedTuples (m := m) P := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    apply (mem_primeSupportedTuples_iff P hP d).mpr
    intro i
    refine ⟨hd'.2 i, ?_⟩
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨d, hd'.1,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩⟩
  have hzero (d : Fin m → ℕ) (hd : ¬ ∀ i, Squarefree (d i)) :
      divisorFourierTerm h s d = 0 := by
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    unfold divisorFourierTerm
    have hz : (∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
        ((d i : ℂ)^(-s i))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hi]
      simp
    rw [hz, zero_mul]
  have hsum : (∑ d ∈ T, ‖divisorFourierTerm h s d‖) =
      ∑ d ∈ T', ‖divisorFourierTerm h s d‖ := by
    dsimp [T']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hd' : ∀ i, Squarefree (d i)
    · simp [hd']
    · simp [hd', hzero d hd']
  rw [hsum]
  calc
    _ ≤ ∑ d ∈ primeSupportedTuples (m := m) P, ‖divisorFourierTerm h s d‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = ∏ p : {p // p ∈ P}, primeLocalAbsoluteSum h p.1 s :=
      finiteDivisorAbsoluteSum_eq_product h P hP s
    _ = ∏ p ∈ P, primeLocalAbsoluteSum h p s :=
      Finset.prod_coe_sort P (fun p : ℕ => primeLocalAbsoluteSum h p s)
    _ ≤ C := primeLocalAbsoluteProduct_bound h P hP s σ hσ hs

/-- A nonsquarefree coordinate makes the divisor Fourier term vanish. -/
theorem divisorFourierTerm_eq_zero_of_not_squarefree {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (d : Fin m → ℕ) (hd : ¬ ∀ i, Squarefree (d i)) :
    divisorFourierTerm h s d = 0 := by
  classical
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  unfold divisorFourierTerm
  have hz : (∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
      ((d i : ℂ)^(-s i))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hi]
    simp
  rw [hz, zero_mul]

/-- The absolutely convergent divisor-density series equals the complete
Euler product; all ordering and prime-cutoff restrictions are removed. -/
theorem divisorFourierTerm_tsum_eq_euler {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (σ : ℝ) (hσ : 0 < σ)
    (hs : ∀ i, σ ≤ (s i).re) (hshift : ∀ i, h i ≠ 0) :
    (∑' d : Fin m → ℕ, divisorFourierTerm h s d) =
      ∏' p : ℕ, paperDensityFactor m h s p := by
  classical
  let cut : ℕ → Finset (Fin m → ℕ) := fun K =>
    primeSupportedTuples (m := m) ((Finset.range K).filter Nat.Prime)
  let f : (Fin m → ℕ) → ℂ := divisorFourierTerm h s
  let trunc : ℕ → (Fin m → ℕ) → ℂ := fun K d => if d ∈ cut K then f d else 0
  have habs : Summable (fun d => ‖f d‖) := divisorFourierTerm_summable_norm h s σ hσ hs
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
    · have hz : f d = 0 := divisorFourierTerm_eq_zero_of_not_squarefree h s d hd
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
  have hfinite (K : ℕ) : (∑' d, trunc K d) = finiteDivisorDensitySum h s K := by
    rw [tsum_eq_sum (s := cut K)]
    · simp [trunc, cut, finiteDivisorDensitySum, f, divisorFourierTerm]
    · intro d hd
      simp [trunc, hd]
  have hsum : Tendsto (finiteDivisorDensitySum h s) atTop (𝓝 (∑' d, f d)) := by
    apply hdom.congr'
    filter_upwards with K
    exact hfinite K
  have heuler : Tendsto (finiteDivisorDensitySum h s) atTop
      (𝓝 (∏' p : ℕ, paperDensityFactor m h s p)) :=
    finiteDivisorDensitySum_tendsto h s hshift (fun i => hσ.trans_le (hs i))
  exact tendsto_nhds_unique hsum heuler

#print axioms divisorFourierTerm_tsum_eq_euler
#print axioms divisorFourierTerm_summable_norm
#print axioms finiteDivisorAbsoluteSum_eq_product
end PrimeShifts
