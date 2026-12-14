module
public import Goldbach.PairFullWeightCorrelations
@[expose] public section

/-! # Shifted interval class means for the actual averaged weight -/

namespace Goldbach

open Filter Finset
open scoped Topology

/-- The class means of the large-summand weight on the literal intervals
`I - p`, uniformly over the small primes at each fixed primorial. -/
def ShiftedWeightPrimeClassMeans (θ : ℝ) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ) : Prop :=
  ∀ w : ℕ, 3 ≤ w → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ p ∈ oddPrimesUpTo (h X), ∀ b ∈ range (primorial w),
      |(1 / X ^ θ) * (∑ n ∈ (intBlock (X - (p : ℝ)) (X ^ θ)).filter
        (fun n => n % primorial w = b), ν X n) - reducedClassMass (primorial w) b| ≤ ε

private theorem two_dvd_primorial (w : ℕ) (hw : 3 ≤ w) : 2 ∣ primorial w :=
  dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩)

private theorem even_of_mod_eq_even {M N a : ℕ} (hM : 2 ∣ M) (ha : Even a) (hN : N % M = a) :
    Even N := by
  have ha₂ : 2 ∣ a := even_iff_two_dvd.mp ha
  have heq := Nat.mod_mod_of_dvd N hM
  rw [hN, Nat.mod_eq_zero_of_dvd ha₂] at heq
  exact even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero heq.symm)

private theorem shifted_class_sum (X Y : ℝ) (M a p : ℕ) (ν : ℕ → ℝ)
    (hM : 0 < M) (hM₂ : 2 ∣ M) (ha : a < M) (haeven : Even a)
    (hp : (p : ℝ) ≤ X) (hY : 0 ≤ Y) :
    (∑ N ∈ (evenBlock X Y).filter (fun N => N % M = a), ν (N - p)) =
      ∑ n ∈ (intBlock (X - (p : ℝ)) Y).filter
        (fun n => n % M = (a + M - p % M) % M), ν n := by
  have hset : (evenBlock X Y).filter (fun N => N % M = a) =
      (intBlock X Y).filter (fun N => N % M = a) := by
    ext N
    simp only [evenBlock, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, even_of_mod_eq_even hM₂ haeven h.2⟩, h.2⟩⟩
  rw [hset, sum_filter, sum_filter, ← sum_intBlock_shift X Y p hp hY]
  apply sum_congr rfl
  intro N hN
  have hNlo := (mem_Ioc.mp hN).1
  have hpN : p ≤ N := (Nat.le_floor hp).trans hNlo.le
  have hc : N % M = a ↔ (N - p) % M = (a + M - p % M) % M := by
    have ht := add_mod_eq_iff_complement M a p (N - p) hM ha
    rwa [Nat.add_sub_of_le hpN] at ht
  exact if_congr hc rfl rfl

/-- Averaging the large weight over the small primes gives the exact
Goldbach class profile from the shifted class means and small-prime
residue frequencies. -/
theorem prescribedBlockClassMeans_of_shiftedWeightPrimeClassMeans
    {θ : ℝ} (_hθ : 0 < θ) (h : ℝ → ℕ) (ν : ℝ → ℕ → ℝ)
    (hh : ∀ᶠ X : ℝ in atTop, 3 ≤ h X) (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ X)
    (hsmall : SmallPrimeResidueFrequencies h)
    (hν : ShiftedWeightPrimeClassMeans θ h ν) :
    PrescribedBlockClassMeans θ (fun X => meanShiftedWeight (ν X) (h X)) := by
  intro w hw a ha
  let M := primorial w
  have hM : 0 < M := primorial_pos w
  have hM₂ := two_dvd_primorial w hw
  have haM : a < M := mem_range.mp ha
  by_cases hae : Even a
  · let conv := fun X : ℝ => ∑ b ∈ range M,
      (((smallPrimeResidue (h X) M b).card : ℝ) / ((oddPrimesUpTo (h X)).card : ℝ)) *
        reducedClassMass M ((a + M - b) % M)
    have hconv : Tendsto conv atTop (𝓝 (primorialApprox w a / (M : ℝ))) := by
      have hlim := tendsto_finsetSum (range M) (fun b hb =>
        (hsmall w hw b hb).mul_const (reducedClassMass M ((a + M - b) % M)))
      simpa only [conv, M, convolution_reducedClassMass] using hlim
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hhalf : 0 < ε / 2 := by positivity
    filter_upwards [hh, hcap, hν w hw (ε / 2) hhalf,
      (Metric.tendsto_nhds.mp hconv) (ε / 2) hhalf, eventually_gt_atTop (0 : ℝ)]
      with X hxH hxC hxν hxConv hX
    let Y := X ^ θ
    let P := oddPrimesUpTo (h X)
    let K : ℝ := P.card
    let E := (evenBlock X Y).filter (fun N => N % M = a)
    let mass := fun p : ℕ => (1 / Y) *
      ∑ n ∈ (intBlock (X - (p : ℝ)) Y).filter (fun n => n % M = (a + M - p % M) % M), ν X n
    let dens := fun p : ℕ => reducedClassMass M ((a + M - p % M) % M)
    have hY : 0 < Y := Real.rpow_pos_of_pos hX _
    have hK : 0 < K := Nat.cast_pos.mpr
      (card_pos.mpr ⟨3, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hxH⟩, Nat.prime_three⟩⟩)
    have hrow (p : ℕ) (hp : p ∈ P) : (1 / Y) * (∑ N ∈ E, ν X (N - p)) = mass p := by
      have hpX := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2 : (p : ℝ) ≤ h X).trans hxC
      rw [shifted_class_sum X Y M a p (ν X) hM hM₂ haM hae hpX hY.le]
    have hmain :
        (1 / Y) * (∑ N ∈ E, meanShiftedWeight (ν X) (h X) N) =
          (1 / K) * ∑ p ∈ P, mass p := by
      unfold meanShiftedWeight
      change (1 / Y) * (∑ N ∈ E, (∑ p ∈ P, ν X (N - p)) / K) = _
      rw [← sum_div, sum_comm]
      have heq : (∑ p ∈ P, mass p) = (1 / Y) * ∑ p ∈ P, ∑ N ∈ E, ν X (N - p) := by
        rw [mul_sum]
        exact sum_congr rfl (fun p hp => (hrow p hp).symm)
      rw [heq]
      ring
    have hconvEq : conv X = (1 / K) * ∑ p ∈ P, dens p := by
      let f := fun b => reducedClassMass M ((a + M - b) % M)
      have hmap : ∀ p ∈ P, p % M ∈ range M :=
        fun p _ => mem_range.mpr (Nat.mod_lt _ hM)
      change _ = (1 / K) * ∑ p ∈ P, f (p % M)
      rw [← sum_fiberwise_of_maps_to hmap (fun p => f (p % M)), mul_sum]
      apply sum_congr rfl
      intro b _
      have hsum : (∑ p ∈ P.filter (fun p => p % M = b), f (p % M)) =
          ((smallPrimeResidue (h X) M b).card : ℝ) * f b := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl (fun p hp => congrArg f (mem_filter.mp hp).2)
      rw [hsum]
      change (↑(#(smallPrimeResidue (h X) M b)) : ℝ) / K * f b = _
      ring
    have herror : |(1 / K) * (∑ p ∈ P, mass p) - (1 / K) * (∑ p ∈ P, dens p)| ≤ ε / 2 := by
      have hrows : (∑ p ∈ P, |mass p - dens p|) ≤ K * (ε / 2) := by
        calc
          _ ≤ ∑ _p ∈ P, ε / 2 := by
            apply sum_le_sum
            intro p hp
            exact hxν p hp _ (mem_range.mpr (Nat.mod_lt _ hM))
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hK.le)]
      refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hrows)
        (one_div_nonneg.mpr hK.le)).trans_eq ?_
      field_simp
    change dist ((1 / Y) * ∑ N ∈ E, meanShiftedWeight (ν X) (h X) N)
      (primorialApprox w a / (M : ℝ)) < ε
    rw [Real.dist_eq] at hxConv ⊢
    rw [hmain]
    rw [hconvEq] at hxConv
    exact (abs_sub_le _ ((1 / K) * ∑ p ∈ P, dens p) _).trans_lt (by linarith)
  · have hoa := Nat.not_even_iff_odd.mp hae
    rw [primorialApprox_eq_zero_of_odd hw hoa, zero_div]
    refine tendsto_const_nhds.congr ?_
    intro X
    have hE : (evenBlock X (X ^ θ)).filter (fun N => N % M = a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro N hN
      obtain ⟨hNe, hnmod⟩ := mem_filter.mp hN
      have hnEven := (mem_filter.mp hNe).2
      have hnD : 2 ∣ N := even_iff_two_dvd.mp hnEven
      have heq := Nat.mod_mod_of_dvd N hM₂
      rw [hnmod, Nat.mod_eq_zero_of_dvd hnD] at heq
      exact hae (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero heq))
    change 0 = (1 / X ^ θ) * ∑ N ∈ (evenBlock X (X ^ θ)).filter (fun N => N % M = a),
      meanShiftedWeight (ν X) (h X) N
    simp [hE]

#print axioms prescribedBlockClassMeans_of_shiftedWeightPrimeClassMeans

end Goldbach
