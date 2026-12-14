module
public import GoldbachPrimeWeightTransfer
public import Goldbach.Theorem1Assembly

@[expose] public section

open Finset Filter
open scoped Topology

namespace Goldbach

private def crossCorr (s : Finset ℤ) (f g : ℤ → ℝ) (d : ℤ) : ℝ :=
  ∑ j ∈ s, f j * g (j + d)

private theorem crossCorr_energy (s t : Finset ℤ) (f g : ℤ → ℝ)
    (hg : ∀ j, j ∉ s → g j = 0) :
    (∑ d ∈ t, (crossCorr s f g d) ^ 2) ≤
      (∑ j ∈ s, |f j|) ^ 2 * (∑ j ∈ s, (g j) ^ 2) :=
  finite_crossCorrelation_energy s t f g hg

private theorem crossCorr_reverse (s : Finset ℤ) (f g : ℤ → ℝ)
    (hf : ∀ j, j ∉ s → f j = 0) (hg : ∀ j, j ∉ s → g j = 0) (d : ℤ) :
    crossCorr s f g d = crossCorr s g f (-d) := by
  let a := s.filter fun j => j + d ∈ s
  let b := s.filter fun j => j - d ∈ s
  have ha : ∑ j ∈ a, f j * g (j + d) = crossCorr s f g d := by
    apply sum_subset (filter_subset _ _)
    intro j hj hnot
    have hjoutside : j + d ∉ s := fun hin => hnot (mem_filter.mpr ⟨hj, hin⟩)
    simp [hg _ hjoutside]
  have hb : ∑ j ∈ b, g j * f (j + -d) = crossCorr s g f (-d) := by
    apply sum_subset (filter_subset _ _)
    intro j hj hnot
    have hjoutside : j + -d ∉ s := by
      rw [← sub_eq_add_neg]
      exact fun hin => hnot (mem_filter.mpr ⟨hj, hin⟩)
    simp [hf _ hjoutside]
  rw [← ha, ← hb]
  apply sum_nbij' (fun j => j + d) (fun j => j - d)
  · intro j hj
    obtain ⟨hjs, hjshift⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjshift, by simpa using hjs⟩
  · intro j hj
    obtain ⟨hjs, hjshift⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjshift, by simpa using hjs⟩
  · simp
  · simp
  · intro j _
    rw [add_assoc, add_neg_cancel, add_zero, mul_comm]

private theorem crossCorr_reflect_energy (h : ℕ) (s : Finset ℤ) (f g : ℤ → ℝ) :
    ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (crossCorr s f g (-d)) ^ 2 =
      ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (crossCorr s f g d) ^ 2 := by
  apply sum_nbij' (fun d => -d) (fun d => -d)
  · intro d hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro d hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · simp
  · simp
  · simp

private theorem mangoldtModelError_supported (h w : ℕ) (j : ℤ)
    (hj : j ∉ Finset.Icc (1 : ℤ) (h : ℤ)) : mangoldtModelError h w j = 0 := by
  simp [mangoldtModelError, show ¬ (1 ≤ j ∧ j ≤ (h : ℤ)) from fun hs => hj (mem_Icc.mpr hs)]

private theorem smallSummandError_supported (h w : ℕ) (j : ℤ)
    (hj : j ∉ Finset.Icc (1 : ℤ) (h : ℤ)) : smallSummandError h w j = 0 := by
  simp [smallSummandError_eq_mangoldt_add_replacement, mangoldtModelError_supported h w j hj,
    primeWeightReplacementError_supported h j hj]

private theorem autocorr_sub_model_eq (h w : ℕ) (d : ℤ) :
    autocorr (smallSummandError h w) h d - autocorr (mangoldtModelError h w) h d =
      crossCorr (Finset.Icc (1 : ℤ) (h : ℤ))
        (primeWeightReplacementError h) (smallSummandError h w) d +
      crossCorr (Finset.Icc (1 : ℤ) (h : ℤ))
        (primeWeightReplacementError h) (mangoldtModelError h w) (-d) := by
  rw [← crossCorr_reverse _ _ _ (mangoldtModelError_supported h w)
    (primeWeightReplacementError_supported h)]
  unfold autocorr crossCorr
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [smallSummandError_eq_mangoldt_add_replacement]
  ring

/-- Finite stability of autocorrelation under replacing the weights. The
square error uses the square of the replacement's absolute mass. -/
theorem autocorr_sub_model_energy_le (h w : ℕ) :
    (∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      (autocorr (smallSummandError h w) h d - autocorr (mangoldtModelError h w) h d) ^ 2) ≤
      2 * (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), |primeWeightReplacementError h j|) ^ 2 *
        (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ),
          ((smallSummandError h w j) ^ 2 + (mangoldtModelError h w j) ^ 2)) := by
  let s := Finset.Icc (1 : ℤ) (h : ℤ)
  let t := Finset.Icc (-(h : ℤ)) (h : ℤ)
  let r := primeWeightReplacementError h
  let f := smallSummandError h w
  let g := mangoldtModelError h w
  have hf := crossCorr_energy s t r f (smallSummandError_supported h w)
  have hg := crossCorr_energy s t r g (mangoldtModelError_supported h w)
  calc
    _ ≤ ∑ d ∈ t, (2 * (crossCorr s r f d) ^ 2 + 2 * (crossCorr s r g (-d)) ^ 2) := by
      apply sum_le_sum
      intro d _
      rw [autocorr_sub_model_eq]
      change (crossCorr s r f d + crossCorr s r g (-d)) ^ 2 ≤ _
      nlinarith [sq_nonneg (crossCorr s r f d - crossCorr s r g (-d))]
    _ = 2 * (∑ d ∈ t, (crossCorr s r f d) ^ 2) + 2 * (∑ d ∈ t, (crossCorr s r g d) ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      change _ + 2 * (∑ d ∈ t, (crossCorr s r g (-d)) ^ 2) = _
      rw [crossCorr_reflect_energy h]
    _ ≤ 2 * ((∑ j ∈ s, |r j|) ^ 2 * ∑ j ∈ s, (f j) ^ 2) +
        2 * ((∑ j ∈ s, |r j|) ^ 2 * ∑ j ∈ s, (g j) ^ 2) := by linarith
    _ = _ := by rw [sum_add_distrib]; ring

private theorem mangoldtModelSquareMass_le (h w : ℕ) (hL : 1 ≤ Real.log (h : ℝ)) :
    (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), (mangoldtModelError h w j) ^ 2) ≤
      (Real.log 4 + 4 + ((primorial w : ℝ) / Nat.totient (primorial w)) ^ 2) *
        ((h : ℝ) * Real.log (h : ℝ)) := by
  let K : ℝ := (primorial w : ℝ) / Nat.totient (primorial w)
  have hK : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [sum_int_interval_eq_nat_interval]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc (0 : ℕ) h,
        (Real.log (h : ℝ) * ArithmeticFunction.vonMangoldt n + K ^ 2) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hpos, hle⟩ := mem_Ioc.mp hn
      have hb : 1 ≤ (n : ℤ) ∧ (n : ℤ) ≤ (h : ℤ) := by omega
      let k : ℝ := if n.Coprime (primorial w) then K else 0
      have hk₀ : 0 ≤ k := by dsimp [k]; split <;> positivity
      have hk₁ : k ≤ K := by dsimp [k]; split <;> linarith
      have hv₀ := @ArithmeticFunction.vonMangoldt_nonneg n
      have hv₁ : ArithmeticFunction.vonMangoldt n ≤ Real.log (h : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle))
      simp only [mangoldtModelError, ite_eq_left hb, Int.toNat_natCast]
      change (ArithmeticFunction.vonMangoldt n - k) ^ 2 ≤ _
      have hV := mul_le_mul_of_nonneg_right hv₁ hv₀
      have hk : k ^ 2 ≤ K ^ 2 := by gcongr
      nlinarith [mul_nonneg hv₀ hk₀]
    _ = Real.log (h : ℝ) * Chebyshev.psi (h : ℝ) + (h : ℝ) * K ^ 2 := by
      simp only [sum_add_distrib, ← mul_sum, Chebyshev.psi, Nat.floor_natCast,
        sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    _ ≤ _ := by
      have hpsi := mul_le_mul_of_nonneg_left
        (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg h : (0 : ℝ) ≤ h)) (show 0 ≤ Real.log (h : ℝ) by linarith)
      have hKh : (h : ℝ) * K ^ 2 ≤ (h : ℝ) * Real.log (h : ℝ) * K ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
        exact mul_le_mul_of_nonneg_right (by simpa using h) (sq_nonneg K)
      change _ ≤ (Real.log 4 + 4 + K ^ 2) * ((h : ℝ) * Real.log (h : ℝ))
      nlinarith only [hpsi, hKh]

private theorem bothSquareMass_eventually_le (w : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ),
        ((smallSummandError h w j) ^ 2 + (mangoldtModelError h w j) ^ 2)) ≤
          C * ((h : ℝ) * Real.log (h : ℝ)) := by
  obtain ⟨C, hC, hrep⟩ := primeWeightReplacementSquareMass_eventually_le
  let B : ℝ := Real.log 4 + 4 + ((primorial w : ℝ) / Nat.totient (primorial w)) ^ 2
  have hB : 0 < B := by
    have h : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp only [B]
    positivity
  refine ⟨3 * B + 2 * C, by positivity, ?_⟩
  have hlog : Tendsto (fun h : ℕ => Real.log (h : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hrep, hlog.eventually_ge_atTop 1] with h hm hL
  have hmodel := mangoldtModelSquareMass_le h w hL
  have hscale : (h : ℝ) ≤ (h : ℝ) * Real.log (h : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  calc
    _ ≤ ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ),
        (3 * (mangoldtModelError h w j) ^ 2 + 2 * (primeWeightReplacementError h j) ^ 2) := by
      apply sum_le_sum
      intro j _
      rw [smallSummandError_eq_mangoldt_add_replacement]
      nlinarith [sq_nonneg (mangoldtModelError h w j - primeWeightReplacementError h j)]
    _ = 3 * (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), (mangoldtModelError h w j) ^ 2) +
        2 * (∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ), (primeWeightReplacementError h j) ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 3 * (B * ((h : ℝ) * Real.log (h : ℝ))) +
        2 * (C * ((h : ℝ) * Real.log (h : ℝ))) := by
      have hb := hm.trans (mul_le_mul_of_nonneg_left hscale hC.le)
      linarith
    _ = _ := by ring

/-- At each fixed `w`, replacing von Mangoldt by the prime weight
costs at most `O_w(h³ / log h)` in squared autocorrelation error. -/
theorem autocorr_sub_model_energy_eventually_le (w : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      (∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (autocorr (smallSummandError h w) h d - autocorr (mangoldtModelError h w) h d) ^ 2) ≤
        C * ((h : ℝ) ^ 3 / Real.log (h : ℝ)) := by
  obtain ⟨A, hA, hmass⟩ := primeWeightReplacementMass_eventually_le
  obtain ⟨B, hB, hsq⟩ := bothSquareMass_eventually_le w
  refine ⟨2 * A ^ 2 * B, by positivity, ?_⟩
  filter_upwards [hmass, hsq, eventually_ge_atTop (2 : ℕ)] with h ha hb hh
  have hL : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < h by omega))
  calc
    _ ≤ _ := autocorr_sub_model_energy_le h w
    _ ≤ 2 * (A * ((h : ℝ) / Real.log (h : ℝ))) ^ 2 *
        (B * ((h : ℝ) * Real.log (h : ℝ))) := by gcongr
    _ = _ := by field_simp

/-- The input autocorrelation estimate in the actual von Mangoldt model. -/
def MangoldtModelU2Uniformity : Prop :=
  ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ w : ℕ, 4 ≤ w → ∀ᶠ h : ℕ in atTop,
    ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (autocorr (mangoldtModelError h w) h d) ^ 2 ≤
      C₀ * (h : ℝ) ^ 3 * ((Real.log (h : ℝ)) ^ (-c) + (w : ℝ) ^ (-c)) ^ 4

/-- The von Mangoldt model estimate implies the paper's prime-weight
uniformity, with the same exponent and a single constant for all `w`. -/
theorem shortGowersU2Uniformity_of_mangoldtModel (hmodel : MangoldtModelU2Uniformity) :
    ShortGowersU2Uniformity := by
  obtain ⟨c, C, hc, hC, hmodel⟩ := hmodel
  refine ⟨c, 2 * (C + 1), hc, by positivity, ?_⟩
  intro w hw
  obtain ⟨B, hB, herror⟩ := autocorr_sub_model_energy_eventually_le w
  let W : ℝ := (w : ℝ) ^ (-c)
  have hW : 0 < W := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < w by omega)) _
  have hlog : Tendsto (fun h : ℕ => Real.log (h : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmodel w hw, herror, hlog.eventually_ge_atTop (B / W ^ 4),
    hlog.eventually_ge_atTop 1] with h hm he hBsmall hL
  let A : ℝ := (Real.log (h : ℝ)) ^ (-c) + W
  have hWA : W ^ 4 ≤ A ^ 4 := by
    have ha : (0 : ℝ) ≤ (Real.log (h : ℝ)) ^ (-c) :=
      Real.rpow_nonneg (by linarith) _
    have hle : W ≤ A := le_add_of_nonneg_left ha
    gcongr
  have hB' : B / Real.log (h : ℝ) ≤ W ^ 4 := by
    apply (div_le_iff₀ (show 0 < Real.log (h : ℝ) by linarith)).mpr
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hW 4)).mp hBsmall
  have he' :
      (∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (autocorr (smallSummandError h w) h d - autocorr (mangoldtModelError h w) h d) ^ 2) ≤
        (h : ℝ) ^ 3 * A ^ 4 := by
    refine he.trans ?_
    rw [show B * ((h : ℝ) ^ 3 / Real.log (h : ℝ)) =
      (h : ℝ) ^ 3 * (B / Real.log (h : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (hB'.trans hWA) (by positivity)
  calc
    _ ≤ ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
      (2 * (autocorr (mangoldtModelError h w) h d) ^ 2 +
        2 * (autocorr (smallSummandError h w) h d - autocorr (mangoldtModelError h w) h d) ^ 2) := by
      apply sum_le_sum
      intro d _
      nlinarith [sq_nonneg (autocorr (smallSummandError h w) h d -
        2 * autocorr (mangoldtModelError h w) h d)]
    _ = 2 * (∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (autocorr (mangoldtModelError h w) h d) ^ 2) +
        2 * (∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          (autocorr (smallSummandError h w) h d - autocorr (mangoldtModelError h w) h d) ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (C * (h : ℝ) ^ 3 * A ^ 4) + 2 * ((h : ℝ) ^ 3 * A ^ 4) := by linarith
    _ = _ := by change _ = 2 * (C + 1) * (h : ℝ) ^ 3 * A ^ 4; ring

/-- The power-cutoff pair moment, exceptional fraction and count
approximation from the window and von Mangoldt model estimates. -/
theorem goldbachSmallSummand_asymptotic_of_windowAndMangoldtModel
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηθ : η < θ)
    (hWin : BackwardWindowMeanSquare θ η) (hModel : MangoldtModelU2Uniformity) :
    Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) ⌊X ^ η⌋₊)
      atTop (𝓝 goldbachConst) ∧
    Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ θ) ⌊X ^ η⌋₊ : ℝ) / X ^ θ)
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ =>
      blockL2Sq X (X ^ θ) fun n =>
        (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
          (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n)
      atTop (𝓝 0) :=
  goldbachSmallSummand_asymptotic_of_windowAndU2_proved hθ0 hθ1 hη0 hηθ hWin
    (shortGowersU2Uniformity_of_mangoldtModel hModel)

end Goldbach
