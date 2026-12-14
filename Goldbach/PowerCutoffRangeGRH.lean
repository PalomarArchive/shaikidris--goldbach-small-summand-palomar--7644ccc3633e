module
public import Goldbach.PowerCutoffGRH
@[expose] public section

/-!
# General Power-Cutoff Range `2/3 < θ < 1`, `1/3 < η < min(θ, 3/4)` and Approaching-Limit Corollary

Generalizes the backward-window mean-square estimate under Dirichlet GRH from
the single block exponent `θ = 3/4` to every `2/3 < θ < 1` and every
`1/3 < η < min(θ, 3/4)`, and derives the approaching-limit `1/3 + ε(X)`
corollary by diagonalization.
-/

namespace Goldbach
open Real Finset Filter PrimeShifts
open scoped Topology

private noncomputable def backwardWindowRateGeneral (θ η X : ℝ) : ℝ :=
  (log X) ^ 2 / X ^ (θ - 2 / 3 : ℝ) + 8 * ((log X) ^ 4 / X ^ (2 * η - 2 / 3 : ℝ))

private theorem backward_window_rate_general_limit {θ η : ℝ} (hθ : 2 / 3 < θ) (hη : 1 / 3 < η) :
    Tendsto (backwardWindowRateGeneral θ η) atTop (𝓝 0) := by
  have h (N : ℕ) {d : ℝ} (hd : 0 < d) :
      Tendsto (fun X : ℝ => (log X) ^ N / X ^ d) atTop (𝓝 0) := by
    simpa only [rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (N : ℝ) hd).tendsto_div_nhds_zero
  unfold backwardWindowRateGeneral
  simpa only [mul_zero, add_zero] using
    (h 2 (show (0 : ℝ) < θ - 2 / 3 by linarith)).add
      ((h 4 (show (0 : ℝ) < 2 * η - 2 / 3 by linarith)).const_mul 8)

private theorem backward_window_cost_bound_general {X U θ η : ℝ} (hu : 1 ≤ U) (hux : U ≤ X)
    {l r h : ℕ} (hlen : ((r - l : ℕ) : ℝ) ≤ 2 * X ^ θ) (hh : X ^ η / 2 ≤ (h : ℝ)) :
    windowCost U l r h ≤ (X ^ θ * (h : ℝ) ^ 2) * backwardWindowRateGeneral θ η X := by
  have hu₀ := zero_lt_one.trans_le hu
  have hx := hu₀.trans_le hux
  have hl := log_le_log hu₀ hux
  have hl₀ := log_nonneg hu
  have hL := pow_le_pow_left₀ hl₀ hl 2
  have h₁ : windowHeight U ≤ X ^ (2 / 3 : ℝ) := rpow_le_rpow hu₀.le hux (by norm_num)
  have h₂ : windowRemainder U ^ 2 ≤ X ^ (2 / 3 : ℝ) * (log X) ^ 4 := calc
    _ ≤ (X ^ (1 / 3 : ℝ) * log X ^ 2) ^ 2 := pow_le_pow_left₀
      (by positivity)
      (mul_le_mul (rpow_le_rpow hu₀.le hux (by norm_num)) hL (sq_nonneg _) (by positivity)) _
    _ = _ := by
      rw [mul_pow, ← rpow_mul_natCast hx.le, show (1 / 3 : ℝ) * (↑(2 : ℕ) : ℝ) = 2 / 3 by norm_num]
      ring
  have h₃ : X ^ (2 / 3 : ℝ) * X ^ (θ - 2 / 3 : ℝ) = X ^ θ := by
    rw [← rpow_add hx]; congr 1; ring
  have h₄ : X ^ (2 / 3 : ℝ) * X ^ (2 * η - 2 / 3 : ℝ) = (X ^ η) ^ 2 := by
    rw [← rpow_add hx, ← rpow_mul_natCast hx.le]
    congr 1; push_cast; ring
  unfold windowCost backwardWindowRateGeneral
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (h : ℝ))) hL
      (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [← h₃]
    field_simp
  refine (mul_le_mul hlen h₂ (sq_nonneg _) (by positivity)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = 2 * X ^ θ * (X ^ (2 / 3 : ℝ) * X ^ (2 * η - 2 / 3 : ℝ)) * (log X) ^ 4 := by ring
    _ ≤ 2 * X ^ θ * (2 * (h : ℝ)) ^ 2 * (log X) ^ 4 := by
      rw [h₄]; gcongr; linarith
    _ = _ := by ring

private theorem backward_grid_eventually_general {θ η : ℝ}
    (_hθ : 0 < θ) (hθ' : θ < 1) (hη : 0 < η) (hηθ : η < θ) (hη34 : η < 3 / 4) :
    ∀ᶠ X : ℝ in atTop,
      let Y := X ^ θ
      let h := ⌊X ^ η⌋₊
      let l := ⌊X⌋₊ - (h + 1)
      let r := ⌊X + Y⌋₊ - (h + 1)
      1 ≤ X ∧ 1 ≤ Y ∧ 4 * Y ≤ X ∧ X ^ η / 2 ≤ (h : ℝ) ∧ (h : ℝ) ≤ Y ∧
        h + 1 ≤ ⌊X⌋₊ ∧ ((r - l : ℕ) : ℝ) ≤ 2 * Y ∧ PrimeWindowGrid (3 * X / 4) l r h := by
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (sub_pos.mpr hηθ)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (sub_pos.mpr hη34)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (sub_pos.mpr hθ')).eventually_ge_atTop 8,
    tendsto_log_atTop.eventually_ge_atTop 2] with X hx he hdθ hd34 hq hlog
  let Y := X ^ θ
  let h := ⌊X ^ η⌋₊
  have hx₀ : 0 < X := by linarith
  have hY : 2 * X ^ η ≤ Y := calc
    _ ≤ X ^ (θ - η) * X ^ η := mul_le_mul_of_nonneg_right hdθ (by positivity)
    _ = Y := by unfold Y; rw [← rpow_add hx₀, sub_add_cancel]
  have h34 : 2 * X ^ η ≤ X ^ (3 / 4 : ℝ) := calc
    _ ≤ X ^ (3 / 4 - η) * X ^ η := mul_le_mul_of_nonneg_right hd34 (by positivity)
    _ = X ^ (3 / 4 : ℝ) := by rw [← rpow_add hx₀, sub_add_cancel]
  have hy : 8 * Y ≤ X := calc
    _ ≤ X ^ (1 - θ) * Y := mul_le_mul_of_nonneg_right hq (by unfold Y; positivity)
    _ = X := by unfold Y; rw [← rpow_add hx₀, sub_add_cancel, rpow_one]
  have hU : X ≤ 3 * X / 4 * 2 := by linarith
  have hu₀ : 0 < 3 * X / 4 := by linarith
  have hL : 1 ≤ log (3 * X / 4) := by
    have hh := log_le_log hx₀ hU
    rw [log_mul hu₀.ne' (by norm_num)] at hh
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h₁ : (h : ℝ) ≤ X ^ η := Nat.floor_le (by positivity)
  have h₂ : X ^ η < (h : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₃ : h + 1 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hb := Nat.floor_mono (show X ≤ X + Y by linarith)
  have he' := Nat.floor_le (show 0 ≤ X + Y by linarith)
  have hc : X ^ (3 / 4 : ℝ) ≤ 2 * (3 * X / 4) ^ (3 / 4 : ℝ) := calc
    _ ≤ (3 * X / 4 * 2) ^ (3 / 4 : ℝ) := rpow_le_rpow hx₀.le hU (by norm_num)
    _ = 2 ^ (3 / 4 : ℝ) * (3 * X / 4) ^ (3 / 4 : ℝ) := by rw [mul_rpow hu₀.le (by norm_num), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) (by positivity)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h₃, ?_,
    by linarith, hL, Nat.sub_le_sub_right hb _, ?_, ?_, ?_, by linarith⟩
  · rw [show ⌊X + Y⌋₊ - (h + 1) - (⌊X⌋₊ - (h + 1)) = ⌊X + Y⌋₊ - ⌊X⌋₊ by omega, Nat.cast_sub hb]
    linarith [Nat.lt_floor_add_one X]
  · exact_mod_cast (show 0 < (h : ℝ) by linarith)
  · rw [Nat.cast_sub h₃]
    push_cast
    linarith [Nat.lt_floor_add_one X]
  rw [Nat.cast_add, Nat.cast_sub (h₃.trans hb)]
  push_cast
  linarith

/-- Backward-window mean-square prime counting under Dirichlet GRH throughout
the open range `2/3 < θ < 1` and `1/3 < η < min(θ, 3/4)`. -/
theorem backwardWindowMeanSquare_range_grh (hg : DirichletGRH)
    {θ η : ℝ} (hθ : 2 / 3 < θ) (hθ' : θ < 1) (hη : 1 / 3 < η) (hηθ : η < θ) (hη34 : η < 3 / 4) :
    BackwardWindowMeanSquare θ η := by
  intro W a hW ha
  have ha' : (a % W).Coprime W := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ha
  obtain ⟨C, hC, h⟩ := window_prime_energy_grh hg
  have hlim : Tendsto (fun X : ℝ => 2 * C * backwardWindowRateGeneral θ η X +
      16 * (X ^ θ / X) ^ 2) atTop (𝓝 0) := by
    have hv : Tendsto (fun X : ℝ => X ^ θ / X) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (sub_pos.mpr hθ')).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
      rw [neg_sub, rpow_sub hx, rpow_one]
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
      ((backward_window_rate_general_limit hθ hη).const_mul (2 * C)).add ((hv.pow 2).const_mul 16)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [backward_grid_eventually_general (by linarith) hθ' (by linarith) hηθ hη34,
    eventually_ge_atTop (2 * (W : ℝ))] with X hx hq
  obtain ⟨hx, hy, hs, hlo, hhi, hoff, hlen, hg'⟩ := hx
  have hx₀ := zero_lt_one.trans_le hx
  have he := h hg' W (a % W) (by linarith) (Nat.mod_lt _ hW) ha'
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (backward_window_energy_transfer hx₀ hy hs hg'.positive hhi hoff W (a % W) he).trans ?_
  refine add_le_add ?_ le_rfl
  have hu : 1 ≤ 3 * X / 4 := by linarith [hg'.large]
  have hm := backward_window_cost_bound_general hu (by linarith : 3 * X / 4 ≤ X) hlen hlo
  have hp := hg'.positive
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hC.le)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

/-- All three power-cutoff asymptotic limits under Dirichlet GRH for every
`2/3 < θ < 1` and every `1/3 < η < min(θ, 3/4)`. -/
theorem goldbachSmallSummand_asymptotic_range_grh (hg : DirichletGRH)
    {θ η : ℝ} (hθ : 2 / 3 < θ) (hθ' : θ < 1) (hη : 1 / 3 < η) (hηθ : η < θ) (hη34 : η < 3 / 4) :
    Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) ⌊X ^ η⌋₊)
      atTop (𝓝 goldbachConst) ∧
    Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ θ) ⌊X ^ η⌋₊ : ℝ) / X ^ θ)
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ =>
      blockL2Sq X (X ^ θ) fun n =>
        (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
          (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n)
      atTop (𝓝 0) :=
  goldbachSmallSummand_asymptotic_of_windowAndMangoldtModel
    (by linarith) hθ'.le (by linarith) hηθ
    (backwardWindowMeanSquare_range_grh hg hθ hθ' hη hηθ hη34)
    (mangoldtModelU2Uniformity_grh hg)

/-- Approaching-limit `1/3 + ε(X)` diagonalization corollary: for every
`2/3 < θ < 1`, there exists `ε : ℝ → ℝ` with `ε(X) > 0` and `ε(X) → 0`
such that all three power-cutoff limits hold at `h(X) = ⌊X^(1/3 + ε(X))⌋₊`. -/
theorem goldbachSmallSummand_approaching_oneThird_grh (hg : DirichletGRH)
    {θ : ℝ} (hθ : 2 / 3 < θ) (hθ' : θ < 1) :
    ∃ ε : ℝ → ℝ, (∀ X : ℝ, 0 < ε X) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) ⌊X ^ (1 / 3 + ε X)⌋₊)
        atTop (𝓝 goldbachConst) ∧
      Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ θ) ⌊X ^ (1 / 3 + ε X)⌋₊ : ℝ) / X ^ θ)
        atTop (𝓝 0) ∧
      Tendsto (fun X : ℝ =>
        blockL2Sq X (X ^ θ) fun n =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ (1 / 3 + ε X)⌋₊).card : ℝ)) *
            (smallGoldbachCount ⌊X ^ (1 / 3 + ε X)⌋₊ n : ℝ) - singularSeries n)
        atTop (𝓝 0) := by
  classical
  let δ₀ : ℝ := min (θ - 1 / 3) (5 / 12)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  let η : ℕ → ℝ := fun k => 1 / 3 + δ₀ / ((k : ℝ) + 2)
  let f₁ (X e : ℝ) : ℝ := goldbachPairMoment X (X ^ θ) ⌊X ^ e⌋₊
  let f₂ (X e : ℝ) : ℝ := (exceptionalEvenCount X (X ^ θ) ⌊X ^ e⌋₊ : ℝ) / X ^ θ
  let f₃ (X e : ℝ) : ℝ := blockL2Sq X (X ^ θ) fun n =>
    (Real.log X / ((oddPrimesUpTo ⌊X ^ e⌋₊).card : ℝ)) *
      (smallGoldbachCount ⌊X ^ e⌋₊ n : ℝ) - singularSeries n
  have hη_ok (k : ℕ) : 1 / 3 < η k ∧ η k < θ ∧ η k < 3 / 4 := by
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < δ₀ / ((k : ℝ) + 2) := div_pos hδ₀ (by positivity)
    have hdiv_lt : δ₀ / ((k : ℝ) + 2) < δ₀ := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    refine ⟨by dsimp [η]; linarith,
      by dsimp [η]; linarith [min_le_left (θ - 1 / 3) (5 / 12)],
      by dsimp [η]; linarith [min_le_right (θ - 1 / 3) (5 / 12)]⟩
  have hM_ex : ∀ k : ℕ, ∃ M : ℝ, ∀ X : ℝ, M ≤ X →
      |f₁ X (η k) - goldbachConst| < 1 / ((k : ℝ) + 1) ∧
      |f₂ X (η k)| < 1 / ((k : ℝ) + 1) ∧
      |f₃ X (η k)| < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨h1, h2, h3⟩ := goldbachSmallSummand_asymptotic_range_grh hg hθ hθ'
      (hη_ok k).1 (hη_ok k).2.1 (hη_ok k).2.2
    have hinv : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev1 := (Metric.tendsto_atTop.mp h1) (1 / ((k : ℝ) + 1)) hinv
    have hev2 := (Metric.tendsto_atTop.mp h2) (1 / ((k : ℝ) + 1)) hinv
    have hev3 := (Metric.tendsto_atTop.mp h3) (1 / ((k : ℝ) + 1)) hinv
    obtain ⟨M₁, hM₁⟩ := hev1
    obtain ⟨M₂, hM₂⟩ := hev2
    obtain ⟨M₃, hM₃⟩ := hev3
    refine ⟨max M₁ (max M₂ M₃), fun X hX => ?_⟩
    have hm1 := hM₁ X ((le_max_left _ _).trans hX)
    have hm2 := hM₂ X (((le_max_left _ _).trans (le_max_right _ _)).trans hX)
    have hm3 := hM₃ X (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
    rw [Real.dist_eq] at hm1 hm2 hm3
    rw [sub_zero] at hm2 hm3
    exact ⟨hm1, hm2, hm3⟩
  choose M hM using hM_ex
  let R : ℕ → ℝ := Nat.rec (max (M 0) 0) (fun k rk => max (rk + 1) (M (k + 1)))
  have hR_step (k : ℕ) : R k + 1 ≤ R (k + 1) := le_max_left _ _
  have hR_ge_M (k : ℕ) : M k ≤ R k := by
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact le_max_right _ _
  have hR_ge_nat (k : ℕ) : (k : ℝ) ≤ R k := by
    induction k with
    | zero => simpa [R] using le_max_right (M 0) (0 : ℝ)
    | succ k ih =>
      have := hR_step k
      push_cast; linarith
  have hR_mono : Monotone R := monotone_nat_of_le_succ fun k => by linarith [hR_step k]
  have hR_ex (X : ℝ) : ∃ k : ℕ, X < R (k + 1) := by
    refine ⟨⌊max X 0⌋₊ + 1, ?_⟩
    have h1 : X < ((⌊max X 0⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact (le_max_left X 0).trans_lt (Nat.lt_floor_add_one (max X 0))
    have h2 : ((⌊max X 0⌋₊ + 1 : ℕ) : ℝ) ≤ R (⌊max X 0⌋₊ + 1) := hR_ge_nat _
    have h3 : R (⌊max X 0⌋₊ + 1) < R (⌊max X 0⌋₊ + 2) := by linarith [hR_step (⌊max X 0⌋₊ + 1)]
    linarith
  let idx : ℝ → ℕ := fun X => Nat.find (hR_ex X)
  have hidx_ge (k : ℕ) {X : ℝ} (hX : R k ≤ X) : k ≤ idx X := by
    by_contra hlt
    push Not at hlt
    have hspec : X < R (idx X + 1) := Nat.find_spec (hR_ex X)
    have hle : R (idx X + 1) ≤ R k := hR_mono (Nat.succ_le_of_lt hlt)
    linarith
  have hidx_le {X : ℝ} (hX : R 0 ≤ X) : R (idx X) ≤ X := by
    cases h : idx X with
    | zero => exact hX
    | succ m =>
      have hmin : ¬ (X < R (m + 1)) := by
        have hm : m < idx X := by omega
        exact Nat.find_min (hR_ex X) hm
      linarith
  let ε : ℝ → ℝ := fun X => δ₀ / ((idx X : ℝ) + 2)
  have hε_pos (X : ℝ) : 0 < ε X := div_pos hδ₀ (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨K, hK⟩ := exists_nat_gt (δ₀ / r)
    refine ⟨R K, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos X)]
    have hk : (K : ℝ) ≤ (idx X : ℝ) := by exact_mod_cast hidx_ge K hX
    have hdenom : δ₀ / r < (idx X : ℝ) + 2 := by linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ hr).mp hdenom
      nlinarith)
  have hbound (r : ℝ) (hr : 0 < r) : ∃ B : ℝ, ∀ X : ℝ, B ≤ X →
      |f₁ X (1 / 3 + ε X) - goldbachConst| < r ∧
      |f₂ X (1 / 3 + ε X)| < r ∧
      |f₃ X (1 / 3 + ε X)| < r := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / r)
    refine ⟨R K, fun X hX => ?_⟩
    have hR0 : R 0 ≤ X := (hR_mono (Nat.zero_le K)).trans hX
    have hMX : M (idx X) ≤ X := (hR_ge_M (idx X)).trans (hidx_le hR0)
    have hk : (K : ℝ) ≤ (idx X : ℝ) := by exact_mod_cast hidx_ge K hX
    have hinv_lt : 1 / ((idx X : ℝ) + 1) < r := by
      refine (div_lt_iff₀ (by positivity)).mpr ?_
      have := (div_lt_iff₀ hr).mp hK
      nlinarith
    have hEq : 1 / 3 + ε X = η (idx X) := rfl
    rw [hEq]
    obtain ⟨a1, a2, a3⟩ := hM (idx X) X hMX
    exact ⟨a1.trans hinv_lt, a2.trans hinv_lt, a3.trans hinv_lt⟩
  refine ⟨ε, hε_pos, hε_lim, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]; intro r hr
    obtain ⟨B, hB⟩ := hbound r hr
    exact ⟨B, fun X hX => by rw [Real.dist_eq]; exact (hB X hX).1⟩
  · rw [Metric.tendsto_atTop]; intro r hr
    obtain ⟨B, hB⟩ := hbound r hr
    exact ⟨B, fun X hX => by rw [Real.dist_eq, sub_zero]; exact (hB X hX).2.1⟩
  · rw [Metric.tendsto_atTop]; intro r hr
    obtain ⟨B, hB⟩ := hbound r hr
    exact ⟨B, fun X hX => by rw [Real.dist_eq, sub_zero]; exact (hB X hX).2.2⟩

end Goldbach
