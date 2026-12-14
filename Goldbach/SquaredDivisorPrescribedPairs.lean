module
public import Goldbach.SquaredDivisorDensityAsymptotic
public import Goldbach.PairFullWeightCorrelations
@[expose] public section

/-! # Prescribed-block correlations of the short squared divisor weight -/

namespace Goldbach

open Finset Filter
open scoped Topology ContDiff

/-- The two cutoff squares expand into the four actual signed shifts.
Rounding costs the fourth power of the cutoff, uniformly in the start. -/
theorem squaredDivisorWeight_fullPair_rounding (χ : ℝ → ℝ) {x Y R S : ℝ}
    (hx : 0 ≤ x) (hY : 0 < Y) (hR : 0 ≤ R) (hχ : ∀ t, |χ t| ≤ 1)
    (p q : ℕ) (hp : (p:ℝ) ≤ x) (hq : (q:ℝ) ≤ x) :
    let h := Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q)
    |fullShiftedWeightCorrelation x Y (squaredDivisorWeight S ⌊R⌋₊ (logarithmicDivisorCoeff χ R)) p q -
      S^2 * truncatedDivisorTupleDensity h ⌊R⌋₊ (logarithmicDivisorCoeff χ R)| ≤ S^2*R^4/Y := by
  let D := ⌊R⌋₊
  let a := logarithmicDivisorCoeff χ R
  let f := squaredWeightPairOffsets p q
  let h := Fin.append f f
  have hN (N : ℕ) (hN : N ∈ intBlock x Y) : p ≤ N ∧ q ≤ N := by
    have hlo := (mem_Ioc.mp hN).1.le
    exact ⟨(Nat.le_floor hp).trans hlo,(Nat.le_floor hq).trans hlo⟩
  have hstart (N : ℕ) (hn : N ∈ intBlock x Y) (i : Fin 4) : 0 ≤ (N:ℤ)+h i := by
    obtain ⟨hpN,hqN⟩ := hN N hn
    fin_cases i <;> simp [h,f,squaredWeightPairOffsets_append] <;> omega
  have hRound := truncatedDivisorTuple_interval_density_error hx hY h D a hstart
  have hrow (N : ℕ) : (∏ i, roughDivisorSum D a (((N:ℤ)+h i).toNat)) =
      (roughDivisorSum D a (N-p))^2*(roughDivisorSum D a (N-q))^2 := by
    have hp' : ((N:ℤ)+(-(p:ℤ))).toNat = N-p := by omega
    have hq' : ((N:ℤ)+(-(q:ℤ))).toNat = N-q := by omega
    change (∏ i, roughDivisorSum D a (((N:ℤ)+Fin.append
      (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q) i).toNat)) = _
    rw [squaredWeightPairOffsets_append,Fin.prod_univ_add (a := 2) (b := 2)]
    simp [Fin.prod_univ_two,hp',hq'] <;> ring
  have hmass : (∑ d ∈ Icc 1 D, |a d|) ≤ R :=
    (sum_le_sum fun d _ => logarithmicDivisorCoeff_abs_le χ R 1 hχ d).trans
      ((by simp : (∑ _d ∈ Icc 1 D, (1:ℝ)) = (D:ℝ)).trans_le (Nat.floor_le hR))
  let A := ∑ N ∈ intBlock x Y, ∏ i, roughDivisorSum D a (((N:ℤ)+h i).toNat)
  let F := truncatedDivisorTupleDensity h D a
  have heq : fullShiftedWeightCorrelation x Y (squaredDivisorWeight S D a) p q = S^2*(A/Y) := by
    unfold fullShiftedWeightCorrelation A
    simp_rw [hrow,squaredDivisorWeight]
    have he (N : ℕ) : (S * (roughDivisorSum D a (N-p))^2) *
        (S * (roughDivisorSum D a (N-q))^2) =
        S^2 * ((roughDivisorSum D a (N-p))^2 * (roughDivisorSum D a (N-q))^2) := by ring
    simp_rw [he,← mul_sum]
    ring
  change |fullShiftedWeightCorrelation x Y (squaredDivisorWeight S D a) p q-S^2*F| ≤ _
  rw [heq,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg S)]
  have hMassBound : (∑ d ∈ Icc 1 D, |a d|)^4 / Y ≤ R^4 / Y :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hmass 4) hY.le
  exact (mul_le_mul_of_nonneg_left (hRound.trans hMassBound) (sq_nonneg S)).trans_eq (by ring)

private theorem smallPrime_evenGap {h p q : ℕ} (hp : p ∈ oddPrimesUpTo h) (hq : q ∈ oddPrimesUpTo h) :
    Even ((p:ℤ)-q).natAbs := by
  have hpOdd := (mem_filter.mp hp).2.odd_of_ne_two (by have := (mem_Icc.mp (mem_filter.mp hp).1).1; omega)
  have hqOdd := (mem_filter.mp hq).2.odd_of_ne_two (by have := (mem_Icc.mp (mem_filter.mp hq).1).1; omega)
  have hEven : Even ((p:ℤ)-q) :=
    (show Odd (p:ℤ) by exact_mod_cast hpOdd).sub_odd (by exact_mod_cast hqOdd)
  rw [even_iff_two_dvd] at hEven ⊢
  exact Int.natCast_dvd.mp (show ((2:ℕ):ℤ) ∣ (p:ℤ)-q from hEven)

theorem squaredDivisorPowerRounding_tendsto {σ θ cχ : ℝ} (hσ : 0 < σ) (hcχ : 0 < cχ)
    (hθ : 4*σ < θ) :
    Tendsto (fun X : ℝ => (Real.log (X^σ)/cχ)^2*(X^σ)^4/(X^θ)) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < θ-4*σ by linarith)).tendsto_div_nhds_zero
  have ht' := ht.const_mul ((σ/cχ)^2)
  rw [mul_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  rw [Real.log_rpow hX, show (Real.log X)^((2:ℝ)) = (Real.log X)^2 from Real.rpow_natCast _ 2,
    ← Real.rpow_natCast (X^σ) 4,← Real.rpow_mul hX.le,Real.rpow_sub hX,
    show σ*((4:ℕ):ℝ) = 4*σ by push_cast; ring]
  field_simp [hcχ.ne',(Real.rpow_pos_of_pos hX _).ne'] <;> ring

/-- All shifts up to the manuscript's logarithmic-square cap satisfy the
explicit cutoff and log-cube bounds used by the Euler estimate. -/
theorem squaredCutoff_admissible_shifts {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ X : ℝ in atTop, ∃ D : ℕ, 2 ≤ D ∧ (Real.log X)^2 ≤ D ∧
      (D:ℝ) ≤ (Real.log (X^σ))^3 ∧ (D:ℝ) ≤ X^σ := by
  have ht := (isLittleO_log_rpow_rpow_atTop 2 hσ).tendsto_div_nhds_zero
  have hlim : Tendsto (fun X : ℝ => ((Real.log X)^2+1)/(X^σ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_atTop hσ).inv_tendsto_atTop
    simpa [add_div,one_div,Real.rpow_natCast] using ht.add h
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2/σ^3)),
    hlim.eventually (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1))] with X hX hL hRatio
  let D := ⌈(Real.log X)^2⌉₊
  have hL₂ := (le_max_left (2:ℝ) (2/σ^3)).trans hL
  have hLsq : (2:ℝ)^2 ≤ (Real.log X)^2 := pow_le_pow_left₀ (by norm_num) hL₂ 2
  have hD₀ : (Real.log X)^2 ≤ (D:ℝ) := Nat.le_ceil _
  have hD₁ : (D:ℝ) ≤ (Real.log X)^2+1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have hLσ : 2 ≤ σ^3*Real.log X :=
    (div_le_iff₀ (by positivity : 0 < σ^3)).mp ((le_max_right (2:ℝ) (2/σ^3)).trans hL) |>.trans_eq (mul_comm _ _)
  refine ⟨D,by exact_mod_cast (show (2:ℝ) ≤ D by nlinarith),hD₀,?_,?_⟩
  · rw [Real.log_rpow (by linarith : 0 < X),mul_pow,pow_succ (Real.log X) 2]
    exact hD₁.trans (by nlinarith [mul_le_mul_of_nonneg_left hLσ (sq_nonneg (Real.log X))])
  · exact hD₁.trans ((div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith : 0<X) σ)).mp hRatio |>.le.trans_eq (one_mul _))

/-- The prescribed interval's off-diagonal correlations hold uniformly
through the full logarithmic-square range of small prime shifts. -/
theorem logarithmicSquaredDivisorWeight_fullPair_offDiagonal
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hSupp : ∀ t, 1 < |t| → χ t = 0)
    (hBound : ∀ t, |χ t| ≤ 1) (hcχ : 0 < squaredCutoffEnergy χ)
    {σ θ : ℝ} (hσ : 0 < σ) (hθ : 4*σ < θ) (h : ℝ → ℕ)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X:ℝ) ≤ (Real.log X)^2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ x, (h X:ℝ) ≤ x →
      ∀ p ∈ oddPrimesUpTo (h X), ∀ q ∈ oddPrimesUpTo (h X), p ≠ q →
      |fullShiftedWeightCorrelation x (X^θ) (logarithmicSquaredDivisorWeight χ (squaredCutoffEnergy χ) σ X) p q -
        singularSeries ((p:ℤ)-q).natAbs| ≤ ε := by
  have hHalf : 0 < ε/2 := by positivity
  have hComplete := (tendsto_rpow_atTop hσ).eventually
    (squaredDivisorCompleteDensity_offDiagonal χ hχ hSupp hcχ (ε/2) hHalf)
  have hRound := (squaredDivisorPowerRounding_tendsto hσ hcχ hθ).eventually (eventually_lt_nhds hHalf)
  filter_upwards [hComplete,hRound,squaredCutoff_admissible_shifts hσ,hcap,eventually_gt_atTop (0:ℝ)]
    with X hComplete hRound hD hcap hX x hx p hp q hq hpq
  obtain ⟨D,hD₂,hLD,hDRlog,hDR⟩ := hD
  have hpx := (mem_Icc.mp (mem_filter.mp hp).1).2
  have hqx := (mem_Icc.mp (mem_filter.mp hq).1).2
  have hpD : p ≤ D := by exact_mod_cast (Nat.cast_le.mpr hpx : (p:ℝ) ≤ h X).trans (hcap.trans hLD)
  have hqD : q ≤ D := by exact_mod_cast (Nat.cast_le.mpr hqx : (q:ℝ) ≤ h X).trans (hcap.trans hLD)
  have hp₀ : 0 < p := (mem_filter.mp hp).2.pos
  have hq₀ : 0 < q := (mem_filter.mp hq).2.pos
  have hx₀ : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hp' := (Nat.cast_le.mpr hpx : (p:ℝ) ≤ h X).trans hx
  have hq' := (Nat.cast_le.mpr hqx : (q:ℝ) ≤ h X).trans hx
  have hFinite := squaredDivisorWeight_fullPair_rounding (S := Real.log (X^σ)/squaredCutoffEnergy χ)
    χ hx₀ (Real.rpow_pos_of_pos hX θ) (Real.rpow_nonneg hX.le σ) hBound p q hp' hq'
  have hLimit := hComplete D p q hD₂ hDRlog hDR hp₀ hq₀ hpD hqD hpq (smallPrime_evenGap hp hq)
  let mid := (Real.log (X^σ)/squaredCutoffEnergy χ)^2 *
    truncatedDivisorTupleDensity (Fin.append (squaredWeightPairOffsets p q) (squaredWeightPairOffsets p q))
      ⌊X^σ⌋₊ (logarithmicDivisorCoeff χ (X^σ))
  unfold logarithmicSquaredDivisorWeight
  exact (abs_sub_le _ mid _).trans
    ((add_le_add (hFinite.trans hRound.le) hLimit).trans_eq (by ring))

/-- The uniform diagonal is logarithmic, including for the literal
interval start. -/
theorem logarithmicSquaredDivisorWeight_fullPair_diagonal
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hSupp : ∀ t, 1 < |t| → χ t = 0)
    (hBound : ∀ t, |χ t| ≤ 1) (hcχ : 0 < squaredCutoffEnergy χ)
    {σ θ : ℝ} (hσ : 0 < σ) (hθ : 4*σ < θ) (h : ℝ → ℕ)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X:ℝ) ≤ (Real.log X)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ x, (h X:ℝ) ≤ x → ∀ p ∈ oddPrimesUpTo (h X),
      fullShiftedWeightCorrelation x (X^θ) (logarithmicSquaredDivisorWeight χ (squaredCutoffEnergy χ) σ X) p p ≤
        C*Real.log X := by
  obtain ⟨C,hC,hCdiag⟩ := squaredDivisorCompleteDensity_diagonal χ hχ hSupp hcχ
  have hComplete := (tendsto_rpow_atTop hσ).eventually hCdiag
  have hRound := (squaredDivisorPowerRounding_tendsto hσ hcχ hθ).eventually (eventually_lt_nhds zero_lt_one)
  refine ⟨1+C*σ, by positivity,?_⟩
  filter_upwards [hComplete,hRound,squaredCutoff_admissible_shifts hσ,hcap,
    Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ),eventually_gt_atTop (0:ℝ)]
    with X hComplete hRound hD hcap hL hX x hx p hp
  obtain ⟨D,_,hLD,_,hDR⟩ := hD
  have hpH := (mem_Icc.mp (mem_filter.mp hp).1).2
  have hpR := (Nat.cast_le.mpr hpH : (p:ℝ) ≤ h X).trans (hcap.trans (hLD.trans hDR))
  have hp₀ : 0 < p := (mem_filter.mp hp).2.pos
  have hx₀ : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hp' := (Nat.cast_le.mpr hpH : (p:ℝ) ≤ h X).trans hx
  have hFinite := squaredDivisorWeight_fullPair_rounding (S := Real.log (X^σ)/squaredCutoffEnergy χ)
    χ hx₀ (Real.rpow_pos_of_pos hX θ) (Real.rpow_nonneg hX.le σ) hBound p p hp' hp'
  have heq : Fin.append (squaredWeightPairOffsets p p) (squaredWeightPairOffsets p p) =
      (fun _ : Fin 4 => -(p:ℤ)) := by ext i; fin_cases i <;> simp [squaredWeightPairOffsets_append]
  simp only [heq] at hFinite
  have hDiag := (le_abs_self _).trans (hComplete p hp₀ hpR)
  have hSum := add_le_add ((le_abs_self _).trans (hFinite.trans hRound.le)) hDiag
  rw [sub_add_cancel] at hSum
  unfold logarithmicSquaredDivisorWeight
  exact hSum.trans (by rw [Real.log_rpow hX]; linarith)

end Goldbach
