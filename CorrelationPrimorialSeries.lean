module
public import CorrelationFourierBox
public import EulerPrimorialTotient
@[expose] public section

namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- The divisor term with all primes in S excluded from every coordinate. -/
noncomputable def primorialDivisorFourierTerm {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (d : Fin m → ℕ) : ℂ := by
  classical
  exact if ∀ i, ∀ p ∈ S, ¬ p ∣ d i then divisorFourierTerm h s d else 0

/-- The absolutely convergent divisor series with the primorial primes
excluded equals the corresponding modified density Euler product. -/
theorem primorialDivisorFourierTerm_tsum_eq_euler {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (σ : ℝ) (hσ : 0 < σ) (hs : ∀ i, σ ≤ (s i).re)
    (hshift : ∀ i, h i ≠ 0) :
    (∑' d : Fin m → ℕ, primorialDivisorFourierTerm h s S d) =
      ∏' p : ℕ, primorialDensityFactor m h s S p := by
  classical
  let P : ℕ → Finset ℕ := fun K => ((Finset.range K).filter Nat.Prime).filter (fun p => p ∉ S)
  let cut : ℕ → Finset (Fin m → ℕ) := fun K => primeSupportedTuples (m := m) (P K)
  let f : (Fin m → ℕ) → ℂ := primorialDivisorFourierTerm h s S
  let trunc : ℕ → (Fin m → ℕ) → ℂ := fun K d => if d ∈ cut K then f d else 0
  have hbound0 (d : Fin m → ℕ) : ‖f d‖ ≤ ‖divisorFourierTerm h s d‖ := by
    change ‖(if ∀ i, ∀ p ∈ S, ¬p ∣ d i then divisorFourierTerm h s d else 0)‖ ≤ _
    split_ifs <;> simp
  have habs : Summable (fun d => ‖f d‖) :=
    (divisorFourierTerm_summable_norm h s σ hσ hs).of_nonneg_of_le (fun _ => norm_nonneg _) hbound0
  have hpoint (d : Fin m → ℕ) : Tendsto (fun K => trunc K d) atTop (𝓝 (f d)) := by
    by_cases hv : ∀ i, ∀ p ∈ S, ¬p ∣ d i
    · by_cases hd : ∀ i, Squarefree (d i)
      · let Q : Finset ℕ := Finset.univ.biUnion (fun i : Fin m => (d i).primeFactors)
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (Q.sup id + 1)] with K hK
        have hP (p : ℕ) (hp : p ∈ P K) : p.Prime :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hmem : d ∈ cut K := by
          apply (mem_primeSupportedTuples_iff _ hP d).mpr
          intro i
          refine ⟨hd i, ?_⟩
          intro p hp
          have hpQ : p ∈ Q := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
          have hlt : p < K := lt_of_le_of_lt (Finset.le_sup (f := id) hpQ) (by omega)
          have hpS : p ∉ S := by
            intro hpS
            exact hv i p hpS (Nat.mem_primeFactors.mp hp).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hlt, (Nat.mem_primeFactors.mp hp).1⟩, hpS⟩
        simp [trunc, hmem]
      · have hz : f d = 0 := by
          simp [f, primorialDivisorFourierTerm, divisorFourierTerm_eq_zero_of_not_squarefree h s d hd]
        have heq : (fun K => trunc K d) = fun _ => (0:ℂ) := by
          funext K
          simp [trunc, hz]
        rw [heq, hz]
        exact tendsto_const_nhds
    · have hz : f d = 0 := by simp [f, primorialDivisorFourierTerm, hv]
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
  have hfinite (K : ℕ) : (∑' d, trunc K d) =
      ∑ d ∈ cut K, divisorFourierTerm h s d := by
    rw [tsum_eq_sum (s := cut K)]
    · apply Finset.sum_congr rfl
      intro d hd
      have hP (p : ℕ) (hp : p ∈ P K) : p.Prime :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have htuple := (mem_primeSupportedTuples_iff _ hP d).mp hd
      have hv : ∀ i, ∀ p ∈ S, ¬p ∣ d i := by
        intro i p hpS hpd
        have hpF : p ∈ (d i).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hS p hpS, hpd, (htuple i).1.ne_zero⟩
        have hpP := (htuple i).2 hpF
        exact (Finset.mem_filter.mp hpP).2 hpS
      have hf_eq : f d = divisorFourierTerm h s d := by
        change (if ∀ i, ∀ p ∈ S, ¬p ∣ d i then divisorFourierTerm h s d else 0) = _
        split_ifs; rfl
      simp only [trunc, hd, ↓reduceIte, hf_eq]
    · intro d hd
      simp [trunc, hd]
  have hsum : Tendsto (fun K => ∑ d ∈ cut K, divisorFourierTerm h s d) atTop
      (𝓝 (∑' d, f d)) := by
    apply hdom.congr'
    filter_upwards with K
    exact hfinite K
  have hspos (i : Fin m) : 0 < (s i).re := hσ.trans_le (hs i)
  have hhas := primorialDensityFactor_hasProd m h s S hshift hspos
  have hprod := hhas.tendsto_prod_nat
  have hsumProd : Tendsto (fun K => ∑ d ∈ cut K, divisorFourierTerm h s d) atTop
      (𝓝 ((∏' p : ℕ, primorialQuotientFactor m h s S p) *
        ∏ U ∈ shiftSubsetFamily h,
          (riemannZeta (1 + ∑ i ∈ U, s i)) ^ ((-1 : ℤ)^U.card))) := by
    apply hprod.congr'
    filter_upwards with K
    have hP (p : ℕ) (hp : p ∈ P K) : p.Prime :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hfiniteEq := finitePrimeEulerProduct_eq_divisorTuples h (P K) hP s
    change (∏ p ∈ Finset.range K, primorialDensityFactor m h s S p) =
      ∑ d ∈ primeSupportedTuples (P K), divisorFourierTerm h s d
    change (∏ p : {p // p ∈ P K}, paperSourceFactor m h p.1 s) =
      ∑ d ∈ primeSupportedTuples (P K), divisorFourierTerm h s d at hfiniteEq
    rw [← hfiniteEq]
    have hsort : (∏ p : {p // p ∈ P K}, paperSourceFactor m h p.1 s) =
        ∏ p ∈ P K, paperSourceFactor m h p s :=
      Finset.prod_coe_sort (P K) (fun p : ℕ => paperSourceFactor m h p s)
    rw [hsort]
    dsimp only [P]
    rw [Finset.prod_filter, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hpS : p ∈ S <;> by_cases hpprime : p.Prime <;>
      simp [primorialDensityFactor, paperDensityFactor, hpS, hpprime]
  have ht := tendsto_nhds_unique hsum hsumProd
  change (∑' d, primorialDivisorFourierTerm h s S d) = _ at ht
  rw [hhas.tprod_eq]
  exact ht

/-- Excluding the cutoff primes is exactly coprimality to the primorial. -/
theorem coprime_primorial_iff (K d : ℕ) :
    d.Coprime (primorial K) ↔ ∀ p ∈ primeCutoff K, ¬p ∣ d := by
  classical
  have hprim : primorial K = ∏ p ∈ primeCutoff K, p := rfl
  rw [hprim, Nat.coprime_prod_right_iff]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
  rw [Nat.coprime_comm, hpprime.coprime_iff_not_dvd]

/-- The excluded-prime series uses exactly the paper's coprimality-to-W
restriction on each coordinate. -/
theorem primorialDivisorFourierTerm_eq_coprime {m : ℕ} (h : Fin m → ℤ)
    (s : Fin m → ℂ) (K : ℕ) (d : Fin m → ℕ) :
    primorialDivisorFourierTerm h s (primeCutoff K) d =
      if ∀ i, (d i).Coprime (primorial K) then divisorFourierTerm h s d else 0 := by
  classical
  unfold primorialDivisorFourierTerm
  simp only [coprime_primorial_iff]

#print axioms primorialDivisorFourierTerm_eq_coprime
#print axioms coprime_primorial_iff
#print axioms primorialDivisorFourierTerm_tsum_eq_euler
end PrimeShifts
