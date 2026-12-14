module
public import Goldbach.SquaredDivisorDensityRepresentation
public import Goldbach.SquaredDivisorEulerFactors
public import Goldbach.SquaredDivisorDoubleKernel
public import CorrelationFourierTest
@[expose] public section

/-! # Uniform complete densities at the actual squared cutoff -/

namespace Goldbach

open Finset Filter MeasureTheory PrimeShifts GoldbachEvenClasses
open scoped SchwartzMap Topology ContDiff

/-- The actual smooth cutoff provides the damped Schwartz representation
used in both the finite density and the physical integral. -/
theorem squaredDivisorTest_dampedRep {m : ℕ} (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχSupp : ∀ x, 1 < |x| → χ x = 0) :
    ∃ W : 𝓢((Fin m → ℝ), ℂ), CorrelationDampedRep (squaredDivisorTest m χ) W :=
  compact_test_damped_fourier (squaredDivisorTest m χ)
    (squaredDivisorTest_compactSupport hχSupp) (squaredDivisorTest_contDiff hχ)

/-- Normalize by one factor of `log R` per distinct translate. -/
noncomputable def normalizedSquaredCutoffDensity {m : ℕ} (χ : ℝ → ℝ) (R : ℝ)
    (h : Fin m → ℤ) (K : ℕ) : ℝ :=
  (Real.log R)^(shiftValues h).card *
    truncatedDivisorTupleDensity h ⌊R⌋₊ (coprimeLogarithmicDivisorCoeff χ R (_root_.primorial K))

/-- The normalized divisor density has the actual zero-frequency
coefficient times the physical cutoff integral. -/
theorem normalizedSquaredCutoffDensity_uniform {m : ℕ} (χ : ℝ → ℝ) (hχ : ∀ x, 1 < x → χ x = 0)
    (W : 𝓢((Fin m → ℝ), ℂ)) (hW : CorrelationDampedRep (squaredDivisorTest m χ) W)
    (A : ℝ) (b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      1 ≤ D → (D : ℝ) ≤ R → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) → K ≤ ⌈Real.log R⌉₊ →
      let B := ∏' ℓ : ℕ, integerPrimorialQuotientFactor m h (fun _ => 0) (primeCutoff K) ℓ
      ‖B‖ ≤ A * (Real.log (Real.log R))^b →
      ‖(normalizedSquaredCutoffDensity χ R h K : ℂ) - B * ∫ y, W y * repeatedCoordinateKernel h y‖ ≤ ε := by
  have h := Real.tendsto_log_atTop.eventually (integerDivisorSeries_fixedMask_vanishing_error m W A b ε hε)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with R hR hR₁ h D K hD hDR hshift hbound hK B hB
  have hS (p : ℕ) (hp : p ∈ primeCutoff K) : p.Prime ∧ p ≤ ⌈Real.log R⌉₊ := by
    unfold primeCutoff at hp
    obtain ⟨hpK, hPrime⟩ := mem_filter.mp hp
    exact ⟨hPrime,(Nat.le_of_lt_succ (mem_range.mp hpK)).trans hK⟩
  have hMain := hR h D (primeCutoff K) hD (by rwa [Real.exp_log (by linarith)]) hshift hbound hS hB
  unfold normalizedSquaredCutoffDensity
  push_cast
  rw [truncatedDivisorTupleDensity_fourier_given χ hχ W hW hR₁ h K]
  exact hMain

private theorem primeCutoff_one : primeCutoff 1 = ∅ := by decide

private theorem primorial_one : _root_.primorial 1 = 1 := by decide

private theorem squaredWeightPairOffsets_abs_le {p q D : ℕ} (hp : p ≤ D) (hq : q ≤ D) :
    ∀ i, |Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q) i| ≤ (D:ℤ) := by
  have hp' : (p:ℤ) ≤ D := by exact_mod_cast hp
  have hq' : (q:ℤ) ≤ D := by exact_mod_cast hq
  intro i
  rw [squaredWeightPairOffsets_append]
  fin_cases i <;> simp_all

/-- The complete two-square density tends to the singular series after
normalizing by the exact squared-cutoff energy. -/
theorem squaredDivisorCompleteDensity_offDiagonal (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχSupp : ∀ x, 1 < |x| → χ x = 0) (hc : 0 < squaredCutoffEnergy χ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (D p q : ℕ), 2 ≤ D → (D:ℝ) ≤ (Real.log R)^3 → (D:ℝ) ≤ R →
      0 < p → 0 < q → p ≤ D → q ≤ D → p ≠ q → Even ((p:ℤ)-q).natAbs →
      let h := Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q)
      |(Real.log R / squaredCutoffEnergy χ)^2 *
        truncatedDivisorTupleDensity h ⌊R⌋₊ (logarithmicDivisorCoeff χ R) -
        singularSeries ((p:ℤ)-q).natAbs| ≤ ε := by
  obtain ⟨W,hW⟩ := squaredDivisorTest_dampedRep (m := 4) χ hχ hχSupp
  have hχ₀ (x : ℝ) (hx : 1 < x) : χ x = 0 := hχSupp x (by
    rwa [abs_of_pos (zero_lt_one.trans hx)])
  obtain ⟨C, hC, hsieve⟩ := singularSeries_log_cube_bound
  let cχ := squaredCutoffEnergy χ
  have hErr := normalizedSquaredCutoffDensity_uniform χ hχ₀ W hW (C*27) 3 (ε*cχ^2) (by positivity)
  have hTop := Real.tendsto_log_atTop.eventually_ge_atTop (2:ℝ)
  filter_upwards [hErr,hTop] with R hErr hL D p q hD hDlog hDR hp hq hpD hqD hpq hEven h
  let k := ((p:ℤ)-q).natAbs
  have hk : 0 < k := by dsimp [k]; omega
  have hkD : k ≤ D := by
    dsimp [k]
    omega
  have hlogD : Real.log D ≤ 3 * Real.log (Real.log R) := by
    have hp := Real.log_le_log (by exact_mod_cast (show 0 < D by omega)) hDlog
    simpa only [Real.log_pow,Nat.cast_ofNat] using hp
  have hnn : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have hB : ‖(singularSeries k : ℂ)‖ ≤ (C*27)*(Real.log (Real.log R))^3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (singularSeries_pos k).le]
    calc
      _ ≤ C*(Real.log D)^3 := hsieve D k hD hk hkD
      _ ≤ C*(3*Real.log (Real.log R))^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hnn hlogD 3) hC
      _ = _ := by ring
  have hz : (∏' ℓ : ℕ, integerPrimorialQuotientFactor 4 h (fun _ => 0) (primeCutoff 1) ℓ) =
      (singularSeries k : ℂ) := by
    rw [primeCutoff_one]
    exact squaredWeight_pair_zeroFactor hp hq hpq hEven
  have hMain := hErr h (D : ℤ) 1 (by exact_mod_cast (show 1 ≤ D by omega))
    (by simpa using hDR) (squaredWeightPairOffsets_nonzero hp hq)
    (squaredWeightPairOffsets_abs_le hpD hqD) (by exact_mod_cast (one_le_two.trans hL).trans (Nat.le_ceil _))
    (by rwa [hz])
  rw [hz, squaredDivisorTest_double_pair_kernel χ (hχ.differentiable (by simp)) _
    (squaredWeightPairOffsets_injective hpq) W hW] at hMain
  have hUnmasked : coprimeLogarithmicDivisorCoeff χ R (_root_.primorial 1) =
      logarithmicDivisorCoeff χ R := by rw [primorial_one]; ext d; simp [coprimeLogarithmicDivisorCoeff]
  have hCard : (shiftValues h).card = 2 := squaredWeightPairOffsets_card hpq
  simp only [normalizedSquaredCutoffDensity,hUnmasked,hCard] at hMain
  have hReal : |(Real.log R)^2 * truncatedDivisorTupleDensity h ⌊R⌋₊ (logarithmicDivisorCoeff χ R) -
      singularSeries k*cχ^2| ≤ ε*cχ^2 := by
    simpa only [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] using hMain
  have hId : (Real.log R/cχ)^2 * truncatedDivisorTupleDensity h ⌊R⌋₊ (logarithmicDivisorCoeff χ R) -
      singularSeries k = ((Real.log R)^2 * truncatedDivisorTupleDensity h ⌊R⌋₊ (logarithmicDivisorCoeff χ R) -
        singularSeries k*cχ^2) / cχ^2 := by field_simp [show cχ ≠ 0 from hc.ne'] <;> ring
  change |(Real.log R/cχ)^2 * truncatedDivisorTupleDensity h ⌊R⌋₊ (logarithmicDivisorCoeff χ R) -
    singularSeries k| ≤ ε
  rw [hId, abs_div, abs_of_nonneg (sq_nonneg cχ)]
  exact (div_le_iff₀ (sq_pos_of_pos hc)).mpr hReal

private theorem shiftValues_const {m : ℕ} (hm : 0 < m) (a : ℤ) :
    shiftValues (fun _ : Fin m => a) = {a} := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  ext z
  simp [shiftValues,eq_comm]

/-- On the diagonal all four original signed translates are `-p`.
The complete fourth moment costs one cutoff logarithm. -/
theorem squaredDivisorCompleteDensity_diagonal (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχSupp : ∀ x, 1 < |x| → χ x = 0) (hc : 0 < squaredCutoffEnergy χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ p : ℕ, 0 < p → (p:ℝ) ≤ R →
      |(Real.log R / squaredCutoffEnergy χ)^2 *
        truncatedDivisorTupleDensity (fun _ : Fin 4 => -(p:ℤ)) ⌊R⌋₊ (logarithmicDivisorCoeff χ R)| ≤
          C * Real.log R := by
  obtain ⟨W,hW⟩ := squaredDivisorTest_dampedRep (m := 4) χ hχ hχSupp
  obtain ⟨A,hA,hAint⟩ := repeatedCoordinateKernel_uniform_integral_bound volume W
  have hχ₀ (x : ℝ) (hx : 1 < x) : χ x = 0 := hχSupp x (by
    rwa [abs_of_pos (zero_lt_one.trans hx)])
  have hErr := normalizedSquaredCutoffDensity_uniform χ hχ₀ W hW 1 0 1 zero_lt_one
  let cχ := squaredCutoffEnergy χ
  refine ⟨(1+A)/cχ^2,by positivity,?_⟩
  filter_upwards [hErr,Real.tendsto_log_atTop.eventually_ge_atTop (2:ℝ)] with R hErr hL p hp hpR
  let h : Fin 4 → ℤ := fun _ => -(p:ℤ)
  have hh (i : Fin 4) : h i ≠ 0 := by simp [h,hp.ne']
  have hAbs (i : Fin 4) : |h i| ≤ (p:ℤ) := by simp [h]
  have hc₁ : 1 ≤ ⌈Real.log R⌉₊ := by exact_mod_cast (one_le_two.trans hL).trans (Nat.le_ceil _)
  have hz : (∏' ℓ : ℕ, integerPrimorialQuotientFactor 4 h (fun _ => 0) (primeCutoff 1) ℓ) = 1 := by
    rw [squaredWeight_constantShift_zeroFactor (by decide : 0 < 4) (hh 0),primorial_one]
    simp
  have hMain := hErr h (p:ℤ) 1 (by exact_mod_cast (show 1 ≤ p by omega))
    (by simpa using hpR) hh hAbs hc₁
    (by rw [hz]; simp)
  have hKernel := (norm_integral_le_integral_norm (fun y => W y * repeatedCoordinateKernel h y)).trans (hAint h)
  rw [hz,one_mul] at hMain
  have hValue : ‖(normalizedSquaredCutoffDensity χ R h 1 : ℂ)‖ ≤ 1+A := by
    have hsum := norm_add_le ((normalizedSquaredCutoffDensity χ R h 1 : ℂ) -
      ∫ y, W y * repeatedCoordinateKernel h y) (∫ y, W y * repeatedCoordinateKernel h y)
    rw [sub_add_cancel] at hsum
    exact hsum.trans (add_le_add hMain hKernel)
  have hUnmasked : coprimeLogarithmicDivisorCoeff χ R (_root_.primorial 1) =
      logarithmicDivisorCoeff χ R := by rw [primorial_one]; ext d; simp [coprimeLogarithmicDivisorCoeff]
  rw [Complex.norm_real, Real.norm_eq_abs] at hValue
  have hcard : (shiftValues h).card = 1 := by
    change (shiftValues (fun _ : Fin 4 => -(p:ℤ))).card = 1
    rw [shiftValues_const (by decide),card_singleton]
  simp only [normalizedSquaredCutoffDensity,hUnmasked,hcard,pow_one] at hValue
  let F := truncatedDivisorTupleDensity h ⌊R⌋₊ (logarithmicDivisorCoeff χ R)
  have hL₀ : 0 ≤ Real.log R := by linarith
  have heq : (Real.log R/cχ)^2 * F = (Real.log R/cχ^2)*(Real.log R*F) := by
    rw [div_pow]
    ring
  change |(Real.log R/cχ)^2 * F| ≤ (1+A)/cχ^2*Real.log R
  rw [heq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.log R/cχ^2)]
  exact (mul_le_mul_of_nonneg_left hValue (by positivity)).trans_eq (by ring)

/-- The masked pair, divided by the fixed period, contributes exactly one
reduced-class share in the limit. -/
theorem squaredDivisorCompleteDensity_reducedClass (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχSupp : ∀ x, 1 < |x| → χ x = 0) (hc : 0 < squaredCutoffEnergy χ) (K : ℕ) :
    Tendsto (fun R : ℝ => (Real.log R / squaredCutoffEnergy χ) / (_root_.primorial K:ℝ) *
      truncatedDivisorTupleDensity (fun _ : Fin 2 => (1:ℤ)) ⌊R⌋₊
        (coprimeLogarithmicDivisorCoeff χ R (_root_.primorial K))) atTop
      (𝓝 (1/((_root_.primorial K).totient:ℝ))) := by
  obtain ⟨W,hW⟩ := squaredDivisorTest_dampedRep (m := 2) χ hχ hχSupp
  have hχ₀ (x : ℝ) (hx : 1 < x) : χ x = 0 := hχSupp x (by
    rwa [abs_of_pos (zero_lt_one.trans hx)])
  let P := _root_.primorial K
  let cχ := squaredCutoffEnergy χ
  let h : Fin 2 → ℤ := fun _ => 1
  have hP : 0 < P := _root_.primorial_pos _
  have hP₀ : (0:ℝ) < P := by exact_mod_cast hP
  have ht₀ : (0:ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr hP
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hErr := normalizedSquaredCutoffDensity_uniform χ hχ₀ W hW ((P:ℝ)/(P.totient:ℝ)) 0
    (ε*cχ*P/2) (by positivity)
  have hz : (∏' ℓ : ℕ, integerPrimorialQuotientFactor 2 h (fun _ => 0) (primeCutoff K) ℓ) =
      (P:ℂ)/(P.totient:ℂ) := squaredWeight_constantShift_zeroFactor (by decide : 0 < 2) one_ne_zero K
  have hk := squaredDivisorTest_pair_kernel χ (hχ.differentiable (by simp)) W hW
  have he : Fin.append (fun _ : Fin 1 => (1:ℤ)) (fun _ : Fin 1 => 1) = h := by
    ext i
    fin_cases i <;> rfl
  rw [he] at hk
  have hcard : (shiftValues h).card = 1 := by
    change (shiftValues (fun _ : Fin 2 => (1:ℤ))).card = 1
    rw [shiftValues_const (by decide),card_singleton]
  have hTop := Real.tendsto_log_atTop.eventually_ge_atTop (K:ℝ)
  have hFinal : ∀ᶠ R : ℝ in atTop, dist (Real.log R/cχ/(P:ℝ)*
      truncatedDivisorTupleDensity h ⌊R⌋₊ (coprimeLogarithmicDivisorCoeff χ R P)) (1/(P.totient:ℝ)) < ε := by
    filter_upwards [hErr,hTop,eventually_ge_atTop (1:ℝ)] with R hErr hK hR
    have hMain := hErr h 1 K le_rfl (by simpa using hR) (fun _ => one_ne_zero) (fun _ => by simp [h])
      (by exact_mod_cast hK.trans (Nat.le_ceil _)) (by
        rw [hz,norm_div,Complex.norm_natCast,Complex.norm_natCast,pow_zero,mul_one])
    rw [hz,hk] at hMain
    simp only [normalizedSquaredCutoffDensity,hcard,pow_one] at hMain
    let F := truncatedDivisorTupleDensity h ⌊R⌋₊ (coprimeLogarithmicDivisorCoeff χ R P)
    have hReal : |Real.log R*F - (P:ℝ)/(P.totient:ℝ)*cχ| ≤ ε*cχ*P/2 := by
      simpa only [← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_mul,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hMain
    have heq : Real.log R/cχ/(P:ℝ)*F-1/(P.totient:ℝ) =
        (Real.log R*F-(P:ℝ)/(P.totient:ℝ)*cχ)/(cχ*P) := by
      field_simp [show cχ ≠ 0 from hc.ne',hP₀.ne',ht₀.ne'] <;> ring
    rw [Real.dist_eq,heq,abs_div,abs_of_pos (mul_pos hc hP₀)]
    apply (div_lt_iff₀ (mul_pos hc hP₀)).mpr
    refine hReal.trans_lt ?_
    have hp : 0 < ε*cχ*P := by positivity
    linarith
  exact eventually_atTop.mp hFinal

end Goldbach
