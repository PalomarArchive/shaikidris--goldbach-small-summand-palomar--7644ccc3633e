module
public import Goldbach.IntegerPrimorialZero
public import Goldbach.PrimorialDensityLimit
public import Goldbach.SingularSeries
public import MomentFourthShiftValues
public import EulerMertensCutoff
@[expose] public section

/-! # Zero-frequency factors for the shifted squared divisor weight -/

namespace Goldbach

open Finset Filter PrimeShifts GoldbachEvenClasses
open scoped Topology

/-- The manuscript's signed translates at a total `N`. -/
def squaredWeightPairOffsets (p q : ℕ) (i : Fin 2) : ℤ :=
  if i = 0 then -(p : ℤ) else -(q : ℤ)

theorem squaredWeightPairOffsets_append (p q : ℕ) :
    Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q) =
      ![-(p:ℤ),-(q:ℤ),-(p:ℤ),-(q:ℤ)] := by
  funext i
  fin_cases i <;> rfl

private theorem pairOffset_shiftValues (p q : ℕ) :
    shiftValues (squaredWeightPairOffsets p q) = {-(p : ℤ), -(q : ℤ)} := by
  classical
  ext a
  unfold shiftValues
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [squaredWeightPairOffsets]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [squaredWeightPairOffsets]⟩
    · exact ⟨1, by simp [squaredWeightPairOffsets]⟩

theorem squaredWeightPairOffsets_injective {p q : ℕ} (hpq : p ≠ q) :
    Function.Injective (squaredWeightPairOffsets p q) := by
  intro i j hij
  have hpq' : -(p : ℤ) ≠ -(q : ℤ) := by
    intro hp
    exact hpq (by exact_mod_cast neg_inj.mp hp)
  fin_cases i <;> fin_cases j <;> simp_all [squaredWeightPairOffsets]

theorem squaredWeightPairOffsets_nonzero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ i, Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q) i ≠ 0 := by
  intro i
  rw [squaredWeightPairOffsets_append]
  fin_cases i <;> simp [hp.ne', hq.ne']

private theorem pairOffset_repeated_shiftValues (p q : ℕ) :
    shiftValues (Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q)) =
      {-(p : ℤ), -(q : ℤ)} := by
  rw [shiftValues_append_union, union_self, pairOffset_shiftValues]

theorem squaredWeightPairOffsets_card {p q : ℕ} (hpq : p ≠ q) :
    (shiftValues (Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q))).card = 2 := by
  have hpq' : (-(p : ℤ)) ≠ -(q : ℤ) := by
    intro h
    exact hpq (by exact_mod_cast neg_inj.mp h)
  simp [pairOffset_repeated_shiftValues, hpq']

private theorem pairOffset_residueValues_card (p q ℓ : ℕ) :
    (shiftValues (fun i =>
      Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q) i % (ℓ:ℤ))).card =
        if ℓ ∣ ((p:ℤ)-q).natAbs then 1 else 2 := by
  have hm : shiftValues (fun i =>
      Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q) i % (ℓ:ℤ)) =
      (shiftValues (Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q))).image
        (fun a => a % (ℓ:ℤ)) := by
    unfold shiftValues
    rw [image_image]
    rfl
  have he : (-(p:ℤ)) % (ℓ:ℤ) = (-(q:ℤ)) % (ℓ:ℤ) ↔ ℓ ∣ ((p:ℤ)-q).natAbs := by
    change -(p:ℤ) ≡ -(q:ℤ) [ZMOD (ℓ:ℤ)] ↔ _
    rw [Int.modEq_iff_dvd, show -(q:ℤ) - (-(p:ℤ)) = (p:ℤ)-q by ring, Int.natCast_dvd]
  rw [hm, pairOffset_repeated_shiftValues, image_insert, image_singleton]
  by_cases hd : ℓ ∣ ((p:ℤ)-q).natAbs
  · rw [he.mpr hd]
    simp [hd]
  · have hn := not_congr he |>.mpr hd
    simp [hd, hn]

private theorem pairOffset_localFactor {p q ℓ : ℕ} (hpq : p ≠ q) (hℓ : ℓ.Prime) :
    integerSingularPrimeFactor 4
      (Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q)) ℓ =
      (primorialLocalFactor ℓ ((p:ℤ)-q).natAbs : ℂ) := by
  unfold integerSingularPrimeFactor
  rw [integerPrimorialQuotient_zero_retained _ _ ∅ ℓ hℓ (notMem_empty _),
    pairOffset_residueValues_card, squaredWeightPairOffsets_card hpq]
  unfold primorialLocalFactor
  have h₀ : (ℓ:ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have h₁ : (ℓ:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hℓ.ne_one)
  by_cases hd : ℓ ∣ ((p:ℤ)-q).natAbs
  · simp only [hd, ite_true, Nat.cast_one, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_one]
    field_simp [h₀, h₁]
  · simp only [hd, ite_false, Nat.cast_ofNat, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp [h₀, h₁]
    <;> ring

/-- A common shift gives the expected fixed-class factor. With `K = 1`
there are no excluded primes and the factor is one. -/
theorem squaredWeight_constantShift_zeroFactor {m : ℕ} (hm : 0 < m) {a : ℤ} (ha : a ≠ 0)
    (K : ℕ) :
    (∏' ℓ : ℕ, integerPrimorialQuotientFactor m (fun _ => a) (fun _ => 0) (primeCutoff K) ℓ) =
      (_root_.primorial K : ℂ) / ((_root_.primorial K).totient : ℂ) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hcard (b : ℤ) : (shiftValues (fun _ : Fin m => b)).card = 1 := by
    have he : shiftValues (fun _ : Fin m => b) = {b} := by ext z; simp [shiftValues,eq_comm]
    rw [he, card_singleton]
  have hx (ℓ : ℕ) : integerSingularPrimeFactor m (fun _ => a) ℓ = 1 := by
    by_cases hp : ℓ.Prime
    · unfold integerSingularPrimeFactor
      rw [integerPrimorialQuotient_zero_retained _ _ ∅ ℓ hp (notMem_empty _),
        hcard, hcard, Nat.cast_one, pow_one, div_self]
      have hℓ₀ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hℓ₁ : (ℓ : ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
      intro h
      apply hℓ₁
      field_simp [hℓ₀] at h
      exact sub_eq_zero.mp (by simpa using h)
    · simp [integerSingularPrimeFactor, integerPrimorialQuotientFactor, hp]
  rw [integerPrimorialQuotient_zero_tprod m (fun _ => a) (primeCutoff K) (fun _ => ha)
    (fun _ hℓ => (mem_filter.mp hℓ).2), hcard]
  simp only [hx, ite_self, tprod_one, mul_one, pow_one]
  have h := congrArg Complex.ofReal (primorial_totient_ratio_eq_real_product K)
  push_cast at h
  rw [h]
  apply prod_congr rfl
  intro ℓ hℓ
  have hℓp := (mem_filter.mp hℓ).2
  have hℓ₀ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓp.ne_zero
  have hℓ₁ : (ℓ : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hℓp.ne_one)
  field_simp [hℓ₀,hℓ₁]
  <;> ring

private theorem tendsto_primorialApprox_at_even_gap {k : ℕ} (hk₀ : 0 < k) (hk : Even k) :
    Tendsto (fun w => primorialApprox w k) atTop (𝓝 (singularSeries k)) := by
  have h := (tendsto_twinPrimePartial.const_mul 2).mul_const (singularFactor k)
  rw [← singularSeries_eq_two_twinPrimeConst_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_gt_atTop k] with w hw hkW
  rw [primorialApprox_eq_euler hw hk hk₀.ne']
  have he : k.primeFactors.filter (fun p => 2 < p ∧ p < w) = k.primeFactors.filter (2 < ·) := by
    ext p
    simp only [mem_filter]
    constructor
    · exact fun hh => ⟨hh.1, hh.2.1⟩
    · intro hh
      exact ⟨hh.1, hh.2, lt_of_le_of_lt (Nat.le_of_dvd hk₀ (Nat.mem_primeFactors.mp hh.1).2.1) hkW⟩
  simp [singularFactorTrunc, singularFactor, he]

/-- At distinct signed translates from odd primes, the zero-frequency
product is the manuscript's singular series at their exact difference. -/
theorem squaredWeight_pair_zeroFactor {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hk : Even ((p:ℤ)-q).natAbs) :
    (∏' ℓ : ℕ, integerPrimorialQuotientFactor 4
        (Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q))
        (fun _ => 0) ∅ ℓ) = (singularSeries ((p:ℤ)-q).natAbs : ℂ) := by
  classical
  let k := ((p:ℤ)-q).natAbs
  let h := Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q)
  let B := integerSingularPrimeFactor 4 h
  have hk₀ : 0 < k := by dsimp [k]; omega
  have hb : Multipliable B := by
    have hsum := integerSingularPrimeFactor_summable_deviation 4 h
      (squaredWeightPairOffsets_nonzero hp hq)
    convert multipliable_one_add_of_summable hsum using 1
    funext ℓ
    ring
  have hfinite (w : ℕ) (hw : 3 ≤ w) : (∏ ℓ ∈ range w, B ℓ) = (primorialApprox w k : ℂ) := by
    let P := (range w).filter Nat.Prime
    have hP : (∏ ℓ ∈ range w, B ℓ) = ∏ ℓ ∈ P, B ℓ := by
      dsimp [P]
      rw [prod_filter]
      apply prod_congr rfl
      intro ℓ _
      by_cases hℓ : ℓ.Prime <;> simp [B, integerSingularPrimeFactor, integerPrimorialQuotientFactor, hℓ]
    have h₂ : 2 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
    have hodd : P.erase 2 = (range w).filter (fun ℓ => ℓ.Prime ∧ 2 < ℓ) := by
      ext ℓ
      simp only [P, mem_erase, mem_filter, mem_range]
      constructor
      · rintro ⟨hne, hw, hℓ⟩
        exact ⟨hw,hℓ,by have := hℓ.two_le; omega⟩
      · rintro ⟨hw,hℓ,h₂⟩
        exact ⟨by omega,hw,hℓ⟩
    have hb₂ : B 2 = 2 := by
      rw [show B 2 = (primorialLocalFactor 2 k : ℂ) from pairOffset_localFactor hpq Nat.prime_two]
      have hk₂ : 2 ∣ k := even_iff_two_dvd.mp hk
      norm_num [primorialLocalFactor,hk₂]
    rw [hP, ← mul_prod_erase P B h₂, hodd, hb₂, primorialApprox_eq_localProd hw hk]
    push_cast
    congr 1
    exact prod_congr rfl fun ℓ hℓ => pairOffset_localFactor hpq (mem_filter.mp hℓ).2.1
  have hlim : Tendsto (fun w => (primorialApprox w k:ℂ)) atTop (𝓝 (singularSeries k:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_primorialApprox_at_even_gap hk₀ hk)
  have hlim' : Tendsto (fun w => ∏ ℓ ∈ range w, B ℓ) atTop (𝓝 (singularSeries k:ℂ)) := by
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with w hw
    exact (hfinite w hw).symm
  exact tendsto_nhds_unique hb.hasProd.tendsto_prod_nat hlim'

/-- The exceptional primes dividing a logarithmically bounded gap cost
at most a fixed power of the logarithm of its upper bound. -/
theorem singularSeries_log_cube_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K k : ℕ, 2 ≤ K → 0 < k → k ≤ K →
      singularSeries k ≤ C * (Real.log K)^3 := by
  obtain ⟨C, hC, hm⟩ := small_prime_reciprocal_bound
  refine ⟨2*Real.exp (3*C),by positivity,?_⟩
  intro K k hK hk hkK
  let P := k.primeFactors.filter (2 < ·)
  have hP (ℓ : ℕ) (hℓ : ℓ ∈ P) : ℓ.Prime ∧ ℓ ≤ K := by
    have hp := (Nat.mem_primeFactors.mp (mem_filter.mp hℓ).1)
    exact ⟨hp.1,(Nat.le_of_dvd hk hp.2.1).trans hkK⟩
  have hL : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hp (ℓ : ℕ) (hℓ : ℓ ∈ P) : ((ℓ:ℝ)-1)/((ℓ:ℝ)-2) ≤ Real.exp (3*(1/(ℓ:ℝ))) := by
    have hℓ₃ : (3:ℝ) ≤ ℓ := by exact_mod_cast (show 3 ≤ ℓ from (mem_filter.mp hℓ).2)
    have hℓ₂ : 0 < (ℓ:ℝ)-2 := by linarith
    rw [show ((ℓ:ℝ)-1)/((ℓ:ℝ)-2) = 1+1/((ℓ:ℝ)-2) by field_simp; ring]
    have hfrac : 1/((ℓ:ℝ)-2) ≤ 3/(ℓ:ℝ) :=
      (div_le_div_iff₀ hℓ₂ (by linarith)).mpr (by linarith)
    linarith only [hfrac, Real.add_one_le_exp (3*(1/(ℓ:ℝ))),
      show 3*(1/(ℓ:ℝ)) = 3/(ℓ:ℝ) by ring]
  have hprod : singularFactor k ≤ Real.exp (3*(Real.log (Real.log K)+C)) := by
    calc
      _ ≤ ∏ ℓ ∈ P, Real.exp (3*(1/(ℓ:ℝ))) := prod_le_prod₀
        (fun ℓ hℓ => by
          have hℓ₂ : (2:ℝ) < ℓ := by exact_mod_cast (mem_filter.mp hℓ).2
          exact div_nonneg (by linarith) (by linarith)) hp
      _ = Real.exp (3*∑ ℓ ∈ P, 1/(ℓ:ℝ)) := by rw [← Real.exp_sum, mul_sum]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm K P hK hP) (by norm_num))
  have hexp : Real.exp (3*(Real.log (Real.log K)+C)) = Real.exp (3*C)*(Real.log K)^3 := by
    rw [show 3*(Real.log (Real.log K)+C) = 3*C+(3:ℕ)*Real.log (Real.log K) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log hL]
  rw [singularSeries_eq_two_twinPrimeConst_mul]
  have hF : 0 ≤ singularFactor k := zero_le_one.trans (one_le_singularFactor k)
  calc
    _ ≤ (2:ℝ)*singularFactor k := by
      have h := mul_le_mul_of_nonneg_left twinPrimeConst_le_one (by norm_num : (0:ℝ) ≤ 2)
      simpa using mul_le_mul_of_nonneg_right h hF
    _ ≤ 2*Real.exp (3*(Real.log (Real.log K)+C)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := by rw [hexp]; ring

end Goldbach
