module
public import Goldbach.Theorem1Assembly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
@[expose] public section

/-!
# Prachar Mean-Square Reduction (G1-T6, Release-1 Root 2)

Discharges `BackwardWindowMeanSquare θ η` from `PracharMeanSquare` for every fixed
`0 < θ ≤ 1` and `1 - θ < η < θ` (which automatically forces `θ > 1/2`), via:
1. Unit-interval constancy of `psiProg (y + h) W a - psiProg y W a`;
2. Two-dyadic integer-endpoint covering `[x₁, 2 x₁] ∪ [2 x₁, 4 x₁]` with `x₁ = ⌊(3/4) X⌋₊`;
3. Elementary prime-power removal `O(√(2X) * (log(2X))^3 / X^θ) → 0`;
4. `log q` vs `log X` replacement `O((log 2 / log(X/2))^2) → 0`.
-/

namespace Goldbach

open Filter Finset MeasureTheory Asymptotics

/-- Discrete backward-window Chebyshev sum `∑_{q ∈ Ico (n - h) n, q ≡ a (mod W)} Λ(q)`. -/
noncomputable def psiWindow (n h W a : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Ico (n - h) n).filter (fun q => q % W = a % W),
    ArithmeticFunction.vonMangoldt q

/-- Discrete backward-window prime-only log sum `∑_{q ∈ Ico (n - h) n, q.Prime ∧ q ≡ a (mod W)} log q`. -/
noncomputable def thetaWindow (n h W a : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a % W),
    Real.log (q : ℝ)

/-- Discrete backward-window prime-power (`k ≥ 2`) sum. -/
noncomputable def ppWindow (n h W a : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W),
    ArithmeticFunction.vonMangoldt q

theorem psiWindow_eq_theta_add_pp (n h W a : ℕ) :
    psiWindow n h W a = thetaWindow n h W a + ppWindow n h W a := by
  unfold psiWindow thetaWindow ppWindow
  have hpart : (Finset.Ico (n - h) n).filter (fun q => q % W = a % W) =
      (Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a % W) ∪
      (Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisj : Disjoint
      ((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a % W))
      ((Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W)) := by
    rw [Finset.disjoint_filter]; intro q _ h1 h2; exact h2.1 h1.1
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2.1

/-- On the half-open unit interval `y ∈ [m, m + 1)`, `psiProg (y + h) W a - psiProg y W a`
equals the constant `psiWindow (m + h + 1) h W a`. -/
theorem psiProg_sub_eq_psiWindow_on_unit {m h W a : ℕ} {y : ℝ}
    (hm : (m : ℝ) ≤ y) (hmp : y < (m : ℝ) + 1) :
    psiProg (y + (h : ℝ)) W a - psiProg y W a = psiWindow (m + h + 1) h W a := by
  have hfl_y : ⌊y⌋₊ = m := Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) m]) |>.mpr ⟨hm, hmp⟩
  have hfl_yh : ⌊y + (h : ℝ)⌋₊ = m + h := by
    rw [Nat.floor_add_natCast (by linarith [Nat.cast_nonneg (α := ℝ) m]), hfl_y]
  unfold psiProg psiWindow
  rw [hfl_y, hfl_yh]
  have hsub : (Finset.Icc 1 m).filter (fun j => j % W = a % W) ⊆
      (Finset.Icc 1 (m + h)).filter (fun j => j % W = a % W) := by
    intro j hj
    have ⟨hIcc, hmod⟩ := Finset.mem_filter.mp hj
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hmod⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  congr 1
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hmod⟩, hnot⟩
    have hgt : m < j := by
      by_contra hle
      exact hnot ⟨⟨h1, by omega⟩, hmod⟩
    exact ⟨⟨by omega, by omega⟩, hmod⟩
  · rintro ⟨⟨h1, h2⟩, hmod⟩
    exact ⟨⟨⟨by omega, by omega⟩, hmod⟩, fun h => by omega⟩

/-- The unit-interval integral of `(psiProg (y + h) W a - psiProg y W a - h / φ(W))^2`
over `[m, m + 1]` equals `(psiWindow (m + h + 1) h W a - h / φ(W))^2`. -/
theorem unit_integral_psiProg_sq (m h W a : ℕ) :
    ∫ y in (m : ℝ)..((m : ℝ) + 1),
      (psiProg (y + (h : ℝ)) W a - psiProg y W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 =
    (psiWindow (m + h + 1) h W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 := by
  have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc (m : ℝ) ((m : ℝ) + 1) →
      (psiProg (y + (h : ℝ)) W a - psiProg y W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 =
      (psiWindow (m + h + 1) h W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 := by
    have hne : ∀ᵐ y ∂volume, y ≠ (m : ℝ) + 1 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with y hy hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have h1 : (m : ℝ) ≤ y := le_of_lt hmem.1
    have h2 : y < (m : ℝ) + 1 := lt_of_le_of_ne hmem.2 hy
    rw [psiProg_sub_eq_psiWindow_on_unit h1 h2]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
  simp

/-- Piecewise-constant integrand on unit intervals is interval-integrable on `[a, b]` for `a ≤ b : ℕ`. -/
theorem intervalIntegrable_psiProg_sq (h W a : ℕ) (u v : ℕ) (huv : u ≤ v) :
    IntervalIntegrable
      (fun y : ℝ => (psiProg (y + (h : ℝ)) W a - psiProg y W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2)
      volume (u : ℝ) (v : ℝ) := by
  induction v, huv using Nat.le_induction with
  | base => exact IntervalIntegrable.refl
  | succ k hk ih =>
    have hstep : IntervalIntegrable
        (fun y : ℝ => (psiProg (y + (h : ℝ)) W a - psiProg y W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2)
        volume (k : ℝ) ((k : ℝ) + 1) := by
      refine IntervalIntegrable.congr_ae (f := fun _ : ℝ =>
        (psiWindow (k + h + 1) h W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2)
        intervalIntegrable_const ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      have hne : ∀ᵐ y ∂volume, y ≠ (k : ℝ) + 1 := by rw [ae_iff]; simp
      filter_upwards [hne] with y hy hmem
      rw [Set.uIoc_of_le (by linarith)] at hmem
      have h1 : (k : ℝ) ≤ y := le_of_lt hmem.1
      have h2 : y < (k : ℝ) + 1 := lt_of_le_of_ne hmem.2 hy
      rw [psiProg_sub_eq_psiWindow_on_unit h1 h2]
    simpa [Nat.cast_add, Nat.cast_one] using ih.trans hstep

/-- Sum of unit integrals equals the interval integral over `[u, v]` for `u ≤ v : ℕ`. -/
theorem sum_unit_integrals_eq_intervalIntegral (h W a u v : ℕ) (huv : u ≤ v) :
    ∑ m ∈ Finset.Ico u v,
      (psiWindow (m + h + 1) h W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 =
    ∫ y in (u : ℝ)..(v : ℝ),
      (psiProg (y + (h : ℝ)) W a - psiProg y W a - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Ico u (k + 1) = insert k (Finset.Ico u k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, ← unit_integral_psiProg_sq k h W a, add_comm]
    have hi1 := intervalIntegrable_psiProg_sq h W a u k hk
    have hi2 := intervalIntegrable_psiProg_sq h W a k (k + 1) (Nat.le_succ k)
    push_cast at hi2 ⊢
    exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

/-- Count of non-prime prime-powers `q ∈ Icc 1 N` (`IsPrimePow q ∧ ¬ q.Prime`) is at most
`Nat.sqrt N * (Nat.log 2 N + 1)`. -/
theorem card_nonprime_primePowers_le (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card ≤
      Nat.sqrt N * (Nat.log 2 N + 1) := by
  let B := Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N + 2)
  have hsub : (Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime) ⊆
      B.image (fun pk => pk.1 ^ pk.2) := by
    intro q hq
    have ⟨hIcc, hpp, hnp⟩ := Finset.mem_filter.mp hq
    have ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hIcc
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk_pos, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hnp; exact hnp hp
    have hp_le_sqrt : p ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      have hsq : p * p ≤ p ^ k := by
        rw [← sq]; exact Nat.pow_le_pow_right hp.pos hk2
      exact le_trans hsq hqN
    have hk_le_log : k ≤ Nat.log 2 N := by
      apply Nat.le_log_of_pow_le (by norm_num)
      exact le_trans (Nat.pow_le_pow_left hp.two_le k) hqN
    exact Finset.mem_image.mpr ⟨(p, k),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le_sqrt⟩,
        Finset.mem_Icc.mpr ⟨hk2, by omega⟩⟩, rfl⟩
  calc ((Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card
      ≤ (B.image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hsub
    _ ≤ B.card := Finset.card_image_le
    _ = Nat.sqrt N * (Nat.log 2 N + 1) := by
        dsimp [B]; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        have h1 : Nat.sqrt N + 1 - 1 = Nat.sqrt N := by omega
        have h2 : Nat.log 2 N + 2 + 1 - 2 = Nat.log 2 N + 1 := by omega
        rw [h1, h2]

/-- Elementary prime-power `L²` bound on `intBlock X Y`:
`∑ n ∈ intBlock X Y, (ppWindow n h W a)^2 ≤ h^2 * (log (X + Y))^2 * √(X + Y) * (log_2(X + Y) + 1)`. -/
theorem sum_ppWindow_sq_intBlock_le {X Y : ℝ} {h W a : ℕ}
    (hX : 2 ≤ X) (hY : 0 ≤ Y) (hh : 1 ≤ h) :
    ∑ n ∈ intBlock X Y, (ppWindow n h W a) ^ 2 ≤
      (h : ℝ) ^ 2 * (Real.log (X + Y)) ^ 2 *
        (Real.sqrt (X + Y) * (Real.log (X + Y) / Real.log 2 + 1)) := by
  let N := ⌊X + Y⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hlogXY_nn : 0 ≤ Real.log (X + Y) := Real.log_nonneg (by linarith)
  -- Pointwise upper bound `ppWindow n h W a ≤ h * Real.log (X + Y)`
  have hpp_max : ∀ n ∈ intBlock X Y, ppWindow n h W a ≤ (h : ℝ) * Real.log (X + Y) := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Ioc.mp hn).2
    unfold ppWindow
    calc ∑ q ∈ (Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W),
          ArithmeticFunction.vonMangoldt q
        ≤ ∑ _q ∈ (Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W),
            Real.log (X + Y) := by
          apply Finset.sum_le_sum
          intro q hq
          have hqlt : q < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
          have hle1 := ArithmeticFunction.vonMangoldt_le_log (n := q)
          by_cases hq0 : q = 0
          · subst hq0; simp [ArithmeticFunction.map_zero, hlogXY_nn]
          · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
            have hq_le : (q : ℝ) ≤ X + Y := le_trans (by exact_mod_cast (by omega : q ≤ N))
              (Nat.floor_le (by linarith))
            exact le_trans hle1 (Real.log_le_log hq_pos hq_le)
      _ = (((Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W)).card : ℝ) *
            Real.log (X + Y) := by simp [nsmul_eq_mul]
      _ ≤ (h : ℝ) * Real.log (X + Y) := by
          apply mul_le_mul_of_nonneg_right _ hlogXY_nn
          have hc : ((Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W)).card ≤ h :=
            (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
          exact_mod_cast hc
  -- `L¹` bound `∑ n ∈ intBlock X Y, ppWindow n h W a ≤ h * log(X + Y) * card_nonprime_primePowers N`
  have hpp_nn : ∀ n, 0 ≤ ppWindow n h W a := fun n =>
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hL1 : ∑ n ∈ intBlock X Y, ppWindow n h W a ≤
      (h : ℝ) * Real.log (X + Y) * ((Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1)) := by
    have hrew : ∀ n ∈ intBlock X Y, ppWindow n h W a ≤
        ∑ q ∈ (Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime),
          if q ∈ Finset.Ico (n - h) n then Real.log (X + Y) else 0 := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Ioc.mp hn).2
      unfold ppWindow
      rw [← Finset.sum_filter (p := fun q => q ∈ Finset.Ico (n - h) n)]
      -- Only `q` with `IsPrimePow q` have `vonMangoldt q ≠ 0`
      have hzero : ∀ q ∈ (Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W),
          ¬ IsPrimePow q → ArithmeticFunction.vonMangoldt q = 0 := by
        intro q _ hnot
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right_iff]
        intro h; exact absurd h hnot
      rw [← Finset.sum_filter_of_ne (p := IsPrimePow)
        (fun q hq hne => by by_contra hnot; exact hne (hzero q hq hnot))]
      have hsub : ((Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W)).filter IsPrimePow ⊆
          ((Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).filter (fun q => q ∈ Finset.Ico (n - h) n) := by
        intro q hq
        have ⟨hq1, hpp⟩ := Finset.mem_filter.mp hq
        have ⟨hIco, hnp, _⟩ := Finset.mem_filter.mp hq1
        have hqlt := (Finset.mem_Ico.mp hIco).2
        have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hpp.ne_zero
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, by omega⟩, hpp, hnp⟩, hIco⟩
      calc ∑ q ∈ ((Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W)).filter IsPrimePow,
            ArithmeticFunction.vonMangoldt q
          ≤ ∑ _q ∈ ((Finset.Ico (n - h) n).filter (fun q => ¬ q.Prime ∧ q % W = a % W)).filter IsPrimePow,
              Real.log (X + Y) := by
            apply Finset.sum_le_sum
            intro q hq
            have hpp := (Finset.mem_filter.mp hq).2
            have hqlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hpp.ne_zero)
            have hq_le : (q : ℝ) ≤ X + Y := le_trans (by exact_mod_cast (by omega : q ≤ N))
              (Nat.floor_le (by linarith))
            exact le_trans (ArithmeticFunction.vonMangoldt_le_log (n := q)) (Real.log_le_log hq_pos hq_le)
        _ ≤ ∑ _q ∈ ((Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).filter
              (fun q => q ∈ Finset.Ico (n - h) n), Real.log (X + Y) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hlogXY_nn
    calc ∑ n ∈ intBlock X Y, ppWindow n h W a
        ≤ ∑ n ∈ intBlock X Y,
            ∑ q ∈ (Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime),
              if q ∈ Finset.Ico (n - h) n then Real.log (X + Y) else 0 :=
          Finset.sum_le_sum hrew
      _ = ∑ q ∈ (Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime),
            ∑ n ∈ intBlock X Y, if q ∈ Finset.Ico (n - h) n then Real.log (X + Y) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _q ∈ (Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime),
            (h : ℝ) * Real.log (X + Y) := by
          apply Finset.sum_le_sum
          intro q _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hlogXY_nn
          have hsub : (intBlock X Y).filter (fun n => q ∈ Finset.Ico (n - h) n) ⊆ Finset.Icc (q + 1) (q + h) := by
            intro n hn
            have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hc : ((intBlock X Y).filter (fun n => q ∈ Finset.Ico (n - h) n)).card ≤ h :=
            (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
          exact_mod_cast hc
      _ = (((Finset.Icc 1 N).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ) *
            ((h : ℝ) * Real.log (X + Y)) := by simp [nsmul_eq_mul]
      _ ≤ ((Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1)) * ((h : ℝ) * Real.log (X + Y)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := card_nonprime_primePowers_le N
          exact_mod_cast this
      _ = (h : ℝ) * Real.log (X + Y) * ((Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1)) := by ring
  -- Combine `L^∞ * L^1` and bound `Nat.sqrt N ≤ √(X + Y)` and `Nat.log 2 N ≤ log(X + Y) / log 2`
  have hsq_le : ∑ n ∈ intBlock X Y, (ppWindow n h W a) ^ 2 ≤
      ((h : ℝ) * Real.log (X + Y)) * ∑ n ∈ intBlock X Y, ppWindow n h W a := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hpp_max n hn) (hpp_nn n)
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (X + Y) :=
    le_trans (Real.nat_sqrt_le_real_sqrt (a := N)) (Real.sqrt_le_sqrt (Nat.floor_le (by linarith)))
  have hlog2_le : (Nat.log 2 N : ℝ) ≤ Real.log (X + Y) / Real.log 2 := by
    have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ X + Y :=
      le_trans (by exact_mod_cast hpow) (Nat.floor_le (by linarith))
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
  have hprod_le : (Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1) ≤
      Real.sqrt (X + Y) * (Real.log (X + Y) / Real.log 2 + 1) :=
    mul_le_mul hsqrt_le (by linarith) (by positivity) (Real.sqrt_nonneg _)
  have hstep := le_trans hsq_le (mul_le_mul_of_nonneg_left hL1 (by positivity))
  have hstep2 : (h : ℝ) * Real.log (X + Y) *
      ((h : ℝ) * Real.log (X + Y) * ((Nat.sqrt N : ℝ) * ((Nat.log 2 N : ℝ) + 1))) ≤
      (h : ℝ) * Real.log (X + Y) *
      ((h : ℝ) * Real.log (X + Y) * (Real.sqrt (X + Y) * (Real.log (X + Y) / Real.log 2 + 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity)
  linarith [le_trans hstep hstep2]

set_option maxHeartbeats 800000 in
/-- **Main Reduction (`G1-T6`):**
`PracharMeanSquare` discharges `BackwardWindowMeanSquare θ η` for every `0 < θ ≤ 1` and `1 - θ < η < θ`. -/
theorem pracharMeanSquare_implies_backwardWindowMeanSquare
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηlo : 1 - θ < η) (hηθ : η < θ)
    (hPrachar : PracharMeanSquare) :
    BackwardWindowMeanSquare θ η := by
  intro W a hW hcop
  -- Reduce `a` to `a₀ = a % W ∈ (Finset.range W).filter (Nat.Coprime · W)`
  let a₀ := a % W
  have ha₀_mem : a₀ ∈ (Finset.range W).filter (fun r => Nat.Coprime r W) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hW), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod]
    rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcop
  have ha₀_mod : a₀ % W = a % W := Nat.mod_mod a W
  obtain ⟨C_W, hCW_pos, hP_ev⟩ := hPrachar W hW
  have hθ_half : (1 : ℝ) / 2 < θ := by linarith
  have hgap : 0 < θ + η - 1 := by linarith
  -- Step 1: `psiWindow` mean-square error `T₁(X) := (1 / Y) * ∑ n ∈ intBlock X Y, (psiWindow n h W a₀ / h - 1 / φ(W))^2 → 0`
  have hT1_tendsto : Filter.Tendsto
      (fun X : ℝ => (1 / X ^ θ) * ∑ n ∈ intBlock X (X ^ θ),
        (psiWindow n ⌊X ^ η⌋₊ W a₀ / (⌊X ^ η⌋₊ : ℝ) - 1 / (Nat.totient W : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by
    -- Bound by `C_W * 12 * (Real.log (4 * W * X))^2 / X^(θ + η - 1) → 0`
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (θ + η - 1) / 2 by linarith)).tendsto_div_nhds_zero
    have hpow2 := hlo.pow 2
    simp only [zero_pow (by norm_num : 2 ≠ 0)] at hpow2
    have hlog2_div : Filter.Tendsto (fun X : ℝ => (Real.log X) ^ 2 / X ^ (θ + η - 1))
        Filter.atTop (nhds 0) := by
      refine hpow2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      rw [div_pow, ← Real.rpow_natCast (X ^ ((θ + η - 1) / 2)) 2, ← Real.rpow_mul (le_of_lt hX)]
      congr 2; push_cast; ring
    have hupper : Filter.Tendsto (fun X : ℝ => (48 * C_W) * ((Real.log X) ^ 2 / X ^ (θ + η - 1)))
        Filter.atTop (nhds 0) := by simpa using hlog2_div.const_mul (48 * C_W)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · -- Eventually `x₁ = ⌊(3/4)*X⌋₊` and `x₂ = 2 * x₁` satisfy `hP_ev`
      have hx1_atTop : Filter.Tendsto (fun X : ℝ => (⌊(3 / 4 : ℝ) * X⌋₊ : ℝ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨(4 / 3 : ℝ) * (max b 0 + 1), fun X hX => ?_⟩
        have hlt := Nat.lt_floor_add_one ((3 / 4 : ℝ) * X)
        have : max b 0 + 1 ≤ (3 / 4 : ℝ) * X := by linarith
        linarith [le_max_left b 0]
      have hx2_atTop : Filter.Tendsto (fun X : ℝ => (2 * ⌊(3 / 4 : ℝ) * X⌋₊ : ℝ)) Filter.atTop Filter.atTop := by
        simpa using hx1_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      have hP1 := hx1_atTop.eventually hP_ev
      have hP2 := hx2_atTop.eventually hP_ev
      have hh_atTop : Filter.Tendsto (fun X : ℝ => ⌊X ^ η⌋₊) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro n
        obtain ⟨X₀, hX₀⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hη0) (n : ℝ)
        exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
      have hXη_small : ∀ᶠ X : ℝ in Filter.atTop, X ^ η ≤ (1 / 8 : ℝ) * X := by
        have hsub : Filter.Tendsto (fun X : ℝ => X ^ (η - 1)) Filter.atTop (nhds 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < -(η - 1)) |>.congr (fun X => by ring_nf)
        filter_upwards [hsub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
          eventually_ge_atTop (1 : ℝ)] with X hXr hX1
        have hX_pos : 0 < X := by linarith
        have hmul : X ^ η = X ^ (η - 1) * X := by
          rw [← Real.rpow_add_one (ne_of_gt hX_pos)]; congr 1; ring
        rw [hmul]; nlinarith
      filter_upwards [hP1, hP2, hh_atTop.eventually_ge_atTop 2, hXη_small,
        eventually_ge_atTop (max (4 * (W : ℝ) + 16) (Real.exp 1))] with X hPX1 hPX2 hh2 hη8 hXbig
      set Y : ℝ := X ^ θ
      set h : ℕ := ⌊X ^ η⌋₊
      set x₁N : ℕ := ⌊(3 / 4 : ℝ) * X⌋₊
      set x₂N : ℕ := 2 * x₁N
      have hX_ge16 : 16 ≤ X := by linarith [le_max_left (4 * (W : ℝ) + 16) (Real.exp 1)]
      have hX_pos : 0 < X := by linarith
      have hY_pos : 0 < Y := Real.rpow_pos_of_pos hX_pos θ
      have hY_le_X : Y ≤ X := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hh_le_Xη : (h : ℝ) ≤ X ^ η := Nat.floor_le (by positivity)
      have hXη_le_2h : X ^ η ≤ 2 * (h : ℝ) := by
        have hlt := Nat.lt_floor_add_one (X ^ η)
        have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
        linarith
      -- Check `x₁N ≤ ⌊X⌋₊ - h` and `⌊X + Y⌋₊ - h ≤ 2 * x₂N = 4 * x₁N`
      have hx1_le : (x₁N : ℝ) ≤ (3 / 4 : ℝ) * X := Nat.floor_le (by linarith)
      have hx1_ge : (3 / 4 : ℝ) * X - 1 < (x₁N : ℝ) := by linarith [Nat.lt_floor_add_one ((3 / 4 : ℝ) * X)]
      have hlo_le : x₁N ≤ ⌊X⌋₊ - h := by
        have hflX : X - 1 < (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
        have h1 : (x₁N : ℝ) + (h : ℝ) ≤ (⌊X⌋₊ : ℝ) := by linarith
        have h2 : x₁N + h ≤ ⌊X⌋₊ := by exact_mod_cast h1
        omega
      have hhi_le : ⌊X + Y⌋₊ - h ≤ 2 * x₂N := by
        have hflXY : (⌊X + Y⌋₊ : ℝ) ≤ X + Y := Nat.floor_le (by linarith)
        have h1 : (⌊X + Y⌋₊ : ℝ) ≤ ((2 * x₂N : ℕ) : ℝ) := by dsimp [x₂N]; push_cast; linarith
        have h2 : ⌊X + Y⌋₊ ≤ 2 * x₂N := by exact_mod_cast h1
        omega
      have hh_le_x1 : (h : ℝ) ≤ (x₁N : ℝ) := by linarith
      have hh_le_x2 : (h : ℝ) ≤ (x₂N : ℝ) := by dsimp [x₂N]; push_cast; linarith
      -- Reindex `n ∈ intBlock X Y` by `m = n - h - 1 ∈ Finset.Ico (⌊X⌋₊ - h) (⌊X + Y⌋₊ - h)`
      have hsum_reindex : ∑ n ∈ intBlock X Y,
          (psiWindow n h W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 =
          ∑ m ∈ Finset.Ico (⌊X⌋₊ - h) (⌊X + Y⌋₊ - h),
            (psiWindow (m + h + 1) h W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 := by
        have hfl_mono : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_mono (by linarith)
        have hh_le_flX : h ≤ ⌊X⌋₊ := Nat.le_floor (le_trans hh_le_Xη (by linarith))
        refine Finset.sum_bij (fun n _ => n - h - 1) ?_ ?_ ?_ ?_
        · intro n hn
          have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          have h1 := (Finset.mem_Ioc.mp hn₁).1
          have h2 := (Finset.mem_Ioc.mp hn₂).1
          omega
        · intro m hm
          have ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
          exact ⟨m + h + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          have h1 := (Finset.mem_Ioc.mp hn).1
          have : n - h - 1 + h + 1 = n := by omega
          rw [this]
      -- Bound `∑ m ∈ Ico (⌊X⌋₊ - h) (⌊X + Y⌋₊ - h)` by `∑ m ∈ Ico x₁N (2 * x₂N)` = `∫ x₁..2x₁ + ∫ x₂..2x₂`
      have hsub_Ico : Finset.Ico (⌊X⌋₊ - h) (⌊X + Y⌋₊ - h) ⊆ Finset.Ico x₁N (2 * x₂N) := by
        intro m hm
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hsum_le_int : ∑ m ∈ Finset.Ico (⌊X⌋₊ - h) (⌊X + Y⌋₊ - h),
          (psiWindow (m + h + 1) h W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 ≤
          (∫ y in (x₁N : ℝ)..(2 * (x₁N : ℝ)),
            (psiProg (y + (h : ℝ)) W a₀ - psiProg y W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2) +
          (∫ y in (x₂N : ℝ)..(2 * (x₂N : ℝ)),
            (psiProg (y + (h : ℝ)) W a₀ - psiProg y W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2) := by
        have h1 : ∑ m ∈ Finset.Ico (⌊X⌋₊ - h) (⌊X + Y⌋₊ - h),
            (psiWindow (m + h + 1) h W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 ≤
            ∑ m ∈ Finset.Ico x₁N (2 * x₂N),
              (psiWindow (m + h + 1) h W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun _ _ _ => sq_nonneg _
        have hunion : Finset.Ico x₁N (2 * x₂N) = Finset.Ico x₁N x₂N ∪ Finset.Ico x₂N (2 * x₂N) :=
          (Finset.Ico_union_Ico_eq_Ico (by dsimp [x₂N]; omega) (by dsimp [x₂N]; omega)).symm
        have hdisj : Disjoint (Finset.Ico x₁N x₂N) (Finset.Ico x₂N (2 * x₂N)) :=
          Finset.Ico_disjoint_Ico_consecutive x₁N x₂N (2 * x₂N)
        rw [hunion, Finset.sum_union hdisj,
          sum_unit_integrals_eq_intervalIntegral h W a₀ x₁N x₂N (by dsimp [x₂N]; omega),
          sum_unit_integrals_eq_intervalIntegral h W a₀ x₂N (2 * x₂N) (by dsimp [x₂N]; omega)] at h1
        have heq1 : (x₂N : ℝ) = 2 * (x₁N : ℝ) := by dsimp [x₂N]; push_cast; ring
        have heq2 : ((2 * x₂N : ℕ) : ℝ) = 2 * (x₂N : ℝ) := by push_cast; ring
        have hi1_eq : (∫ y in (x₁N : ℝ)..(x₂N : ℝ),
            (psiProg (y + (h : ℝ)) W a₀ - psiProg y W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2) =
            ∫ y in (x₁N : ℝ)..(2 * (x₁N : ℝ)),
            (psiProg (y + (h : ℝ)) W a₀ - psiProg y W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 := by
          rw [heq1]
        have hi2_eq : (∫ y in (x₂N : ℝ)..((2 * x₂N : ℕ) : ℝ),
            (psiProg (y + (h : ℝ)) W a₀ - psiProg y W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2) =
            ∫ y in (x₂N : ℝ)..(2 * (x₂N : ℝ)),
            (psiProg (y + (h : ℝ)) W a₀ - psiProg y W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 := by
          rw [heq2]
        rwa [hi1_eq, hi2_eq] at h1
      -- Bound each single-residue integral by the sum over all reduced residues, then apply `hPX1` and `hPX2`
      have hsingle_le : ∀ x : ℝ, (0 : ℝ) < x → (h : ℝ) ≤ x →
          (∑ r ∈ (Finset.range W).filter (fun r => Nat.Coprime r W),
            ∫ y in x..(2 * x),
              (psiProg (y + (h : ℝ)) W r - psiProg y W r - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 ≤
            C_W * x * (h : ℝ) * (Real.log ((W : ℝ) * x)) ^ 2) →
          ∫ y in x..(2 * x),
            (psiProg (y + (h : ℝ)) W a₀ - psiProg y W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 ≤
          C_W * x * (h : ℝ) * (Real.log ((W : ℝ) * x)) ^ 2 := by
        intro x hx _ hP
        have hmem_le : ∫ y in x..(2 * x),
            (psiProg (y + (h : ℝ)) W a₀ - psiProg y W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 ≤
            ∑ r ∈ (Finset.range W).filter (fun r => Nat.Coprime r W),
              ∫ y in x..(2 * x),
                (psiProg (y + (h : ℝ)) W r - psiProg y W r - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 :=
          Finset.single_le_sum
            (f := fun r => ∫ y in x..(2 * x),
              (psiProg (y + (h : ℝ)) W r - psiProg y W r - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2)
            (fun r _ => intervalIntegral.integral_nonneg (show x ≤ 2 * x by linarith) (fun _ _ => sq_nonneg _))
            ha₀_mem
        exact le_trans hmem_le hP
      have hx1_pos : (0 : ℝ) < (x₁N : ℝ) := by linarith
      have hx2_pos : (0 : ℝ) < (x₂N : ℝ) := by dsimp [x₂N]; push_cast; linarith
      have hb1 := hsingle_le (x₁N : ℝ) hx1_pos hh_le_x1 (hPX1 h (by omega) hh_le_x1)
      have hb2 := hsingle_le (x₂N : ℝ) hx2_pos hh_le_x2 (by
        have heq : (x₂N : ℝ) = 2 * (x₁N : ℝ) := by dsimp [x₂N]; push_cast; ring
        rw [heq]; exact hPX2 h (by omega) (by linarith))
      -- Bound `log(W * x₁) ≤ 2 * log X` and `log(W * x₂) ≤ 2 * log X` (since `4 * W ≤ X` and `x₂ ≤ 2 * X`)
      have hlogW1 : Real.log ((W : ℝ) * (x₁N : ℝ)) ≤ 2 * Real.log X := by
        have h1 : (W : ℝ) * (x₁N : ℝ) ≤ X ^ 2 := by
          have : (W : ℝ) ≤ X := by linarith [le_max_left (4 * (W : ℝ) + 16) (Real.exp 1)]
          nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow, Nat.cast_ofNat] at h2
      have hlogW2 : Real.log ((W : ℝ) * (x₂N : ℝ)) ≤ 2 * Real.log X := by
        have h1 : (W : ℝ) * (x₂N : ℝ) ≤ X ^ 2 := by
          have hW4 : 4 * (W : ℝ) ≤ X := by linarith [le_max_left (4 * (W : ℝ) + 16) (Real.exp 1)]
          have hx2_le : (x₂N : ℝ) ≤ (3 / 2 : ℝ) * X := by dsimp [x₂N]; push_cast; linarith
          nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow, Nat.cast_ofNat] at h2
      have hlogW1_nn : 0 ≤ Real.log ((W : ℝ) * (x₁N : ℝ)) := by
        apply Real.log_nonneg
        have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
        have hx1_ge1 : (1 : ℝ) ≤ (x₁N : ℝ) := by linarith [hx1_ge, hX_ge16]
        exact one_le_mul_of_one_le_of_one_le hW1 hx1_ge1
      have hlogW2_nn : 0 ≤ Real.log ((W : ℝ) * (x₂N : ℝ)) := by
        apply Real.log_nonneg
        have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
        have hx2_ge1 : (1 : ℝ) ≤ (x₂N : ℝ) := by dsimp [x₂N]; push_cast; linarith [hx1_ge, hX_ge16]
        exact one_le_mul_of_one_le_of_one_le hW1 hx2_ge1
      have htot_sum : ∑ n ∈ intBlock X Y,
          (psiWindow n h W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 ≤
          12 * C_W * X * (h : ℝ) * (Real.log X) ^ 2 := by
        have hsq1 : (Real.log ((W : ℝ) * (x₁N : ℝ))) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
          have hp := pow_le_pow_left₀ hlogW1_nn hlogW1 2
          linarith [show (2 * Real.log X) ^ 2 = 4 * (Real.log X) ^ 2 by ring]
        have hsq2 : (Real.log ((W : ℝ) * (x₂N : ℝ))) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
          have hp := pow_le_pow_left₀ hlogW2_nn hlogW2 2
          linarith [show (2 * Real.log X) ^ 2 = 4 * (Real.log X) ^ 2 by ring]
        have hx2_le : (x₂N : ℝ) ≤ (3 / 2 : ℝ) * X := by dsimp [x₂N]; push_cast; linarith [hx1_le]
        have hb1' : C_W * (x₁N : ℝ) * (h : ℝ) * (Real.log ((W : ℝ) * (x₁N : ℝ))) ^ 2 ≤
            3 * C_W * X * (h : ℝ) * (Real.log X) ^ 2 := by
          have h1 : C_W * (x₁N : ℝ) * (h : ℝ) ≤ C_W * ((3 / 4 : ℝ) * X) * (h : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1_le (le_of_lt hCW_pos)) (le_of_lt hh_pos)
          have h2 := mul_le_mul h1 hsq1 (sq_nonneg _) (by positivity)
          linarith [show C_W * ((3 / 4 : ℝ) * X) * (h : ℝ) * (4 * (Real.log X) ^ 2) =
            3 * C_W * X * (h : ℝ) * (Real.log X) ^ 2 by ring]
        have hb2' : C_W * (x₂N : ℝ) * (h : ℝ) * (Real.log ((W : ℝ) * (x₂N : ℝ))) ^ 2 ≤
            6 * C_W * X * (h : ℝ) * (Real.log X) ^ 2 := by
          have h1 : C_W * (x₂N : ℝ) * (h : ℝ) ≤ C_W * ((3 / 2 : ℝ) * X) * (h : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2_le (le_of_lt hCW_pos)) (le_of_lt hh_pos)
          have h2 := mul_le_mul h1 hsq2 (sq_nonneg _) (by positivity)
          linarith [show C_W * ((3 / 2 : ℝ) * X) * (h : ℝ) * (4 * (Real.log X) ^ 2) =
            6 * C_W * X * (h : ℝ) * (Real.log X) ^ 2 by ring]
        have h0 : 0 ≤ C_W * X * (h : ℝ) * (Real.log X) ^ 2 := by positivity
        have h9 : 3 * C_W * X * (h : ℝ) * (Real.log X) ^ 2 +
            6 * C_W * X * (h : ℝ) * (Real.log X) ^ 2 ≤
            12 * C_W * X * (h : ℝ) * (Real.log X) ^ 2 := by linarith
        exact le_trans (le_of_eq hsum_reindex)
          (le_trans hsum_le_int (le_trans (add_le_add (le_trans hb1 hb1') (le_trans hb2 hb2')) h9))
      -- Pull `1 / h^2` out of the LHS and divide by `Y * h^2`
      have hpull : (1 / Y) * ∑ n ∈ intBlock X Y,
          (psiWindow n h W a₀ / (h : ℝ) - 1 / (Nat.totient W : ℝ)) ^ 2 =
          (1 / (Y * (h : ℝ) ^ 2)) * ∑ n ∈ intBlock X Y,
            (psiWindow n h W a₀ - (h : ℝ) / (Nat.totient W : ℝ)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        field_simp [ne_of_gt hh_pos, ne_of_gt hY_pos]
      rw [hpull]
      have hstep := mul_le_mul_of_nonneg_left htot_sum (by positivity : 0 ≤ 1 / (Y * (h : ℝ) ^ 2))
      refine le_trans hstep ?_
      have hrhs_eq : (1 / (Y * (h : ℝ) ^ 2)) * (12 * C_W * X * (h : ℝ) * (Real.log X) ^ 2) =
          12 * C_W * (X / (Y * (h : ℝ))) * (Real.log X) ^ 2 := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hY_pos]
      rw [hrhs_eq]
      have hX_div : X / (Y * (h : ℝ)) ≤ 2 / X ^ (θ + η - 1) := by
        have hYh : (1 / 2) * (Y * X ^ η) ≤ Y * (h : ℝ) := by
          have := mul_le_mul_of_nonneg_left hXη_le_2h (le_of_lt hY_pos)
          linarith
        have hYX : Y * X ^ η = X ^ (θ + η) := (Real.rpow_add hX_pos θ η).symm
        have hXpow : X / X ^ (θ + η) = 1 / X ^ (θ + η - 1) := by
          rw [div_eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hX_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hX_pos _)),
            one_mul, ← Real.rpow_one_add' (le_of_lt hX_pos) (by linarith)]
          congr 1; ring
        have hinv : 1 / (Y * (h : ℝ)) ≤ 2 / X ^ (θ + η) := by
          rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hX_pos _)]
          linarith
        have hm := mul_le_mul_of_nonneg_left hinv (le_of_lt hX_pos)
        calc X / (Y * (h : ℝ)) = X * (1 / (Y * (h : ℝ))) := by ring
          _ ≤ X * (2 / X ^ (θ + η)) := hm
          _ = 2 * (X / X ^ (θ + η)) := by ring
          _ = 2 / X ^ (θ + η - 1) := by rw [hXpow]; ring
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hX_div (by positivity : 0 ≤ 12 * C_W)) (sq_nonneg (Real.log X))
      have h24 : 12 * C_W * (2 / X ^ (θ + η - 1)) * (Real.log X) ^ 2 ≤
          48 * C_W * ((Real.log X) ^ 2 / X ^ (θ + η - 1)) := by
        have hnn : 0 ≤ C_W * ((Real.log X) ^ 2 / X ^ (θ + η - 1)) := by positivity
        have heq1 : 12 * C_W * (2 / X ^ (θ + η - 1)) * (Real.log X) ^ 2 =
            24 * (C_W * ((Real.log X) ^ 2 / X ^ (θ + η - 1))) := by ring
        have heq2 : 48 * C_W * ((Real.log X) ^ 2 / X ^ (θ + η - 1)) =
            48 * (C_W * ((Real.log X) ^ 2 / X ^ (θ + η - 1))) := by ring
        linarith
      exact le_trans hmul h24
  -- Step 2: `ppWindow` mean-square error `T₂(X) := (1 / Y) * ∑ n ∈ intBlock X Y, (ppWindow n h W a₀ / h)^2 → 0`
  have hT2_tendsto : Filter.Tendsto
      (fun X : ℝ => (1 / X ^ θ) * ∑ n ∈ intBlock X (X ^ θ),
        (ppWindow n ⌊X ^ η⌋₊ W a₀ / (⌊X ^ η⌋₊ : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by
    have hgap2 : 0 < θ - 1 / 2 := by linarith
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (θ - 1 / 2) / 3 by linarith)).tendsto_div_nhds_zero
    have hpow3 := hlo.pow 3
    simp only [zero_pow (by norm_num : 3 ≠ 0)] at hpow3
    have hlog3 : Filter.Tendsto (fun X : ℝ => (Real.log X) ^ 3 / X ^ (θ - 1 / 2))
        Filter.atTop (nhds 0) := by
      refine hpow3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      rw [div_pow, ← Real.rpow_natCast (X ^ ((θ - 1 / 2) / 3)) 3, ← Real.rpow_mul (le_of_lt hX)]
      congr 2; push_cast; ring
    have hupper : Filter.Tendsto (fun X : ℝ => 40 * ((Real.log X) ^ 3 / X ^ (θ - 1 / 2)))
        Filter.atTop (nhds 0) := by simpa using hlog3.const_mul 40
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hh_atTop : Filter.Tendsto (fun X : ℝ => ⌊X ^ η⌋₊) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro n
        obtain ⟨X₀, hX₀⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hη0) (n : ℝ)
        exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
      filter_upwards [hh_atTop.eventually_ge_atTop 1, eventually_ge_atTop (Real.exp 2)] with X hh1 hXe2
      set Y : ℝ := X ^ θ
      set h : ℕ := ⌊X ^ η⌋₊
      have hX2 : 2 ≤ X := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      have hX_pos : 0 < X := by linarith
      have hY_pos : 0 < Y := Real.rpow_pos_of_pos hX_pos θ
      have hY_le_X : Y ≤ X := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
      have hpull : (1 / Y) * ∑ n ∈ intBlock X Y, (ppWindow n h W a₀ / (h : ℝ)) ^ 2 =
          (1 / (Y * (h : ℝ) ^ 2)) * ∑ n ∈ intBlock X Y, (ppWindow n h W a₀) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        field_simp [ne_of_gt hh_pos, ne_of_gt hY_pos]
      rw [hpull]
      have hb := sum_ppWindow_sq_intBlock_le (X := X) (Y := Y) (h := h) (W := W) (a := a₀) hX2 (le_of_lt hY_pos) hh1
      have hstep := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 / (Y * (h : ℝ) ^ 2))
      refine le_trans hstep ?_
      have hcancel : (1 / (Y * (h : ℝ) ^ 2)) *
          ((h : ℝ) ^ 2 * (Real.log (X + Y)) ^ 2 *
            (Real.sqrt (X + Y) * (Real.log (X + Y) / Real.log 2 + 1))) =
          (Real.log (X + Y)) ^ 2 * (Real.sqrt (X + Y) * (Real.log (X + Y) / Real.log 2 + 1)) / Y := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hY_pos]
      rw [hcancel]
      have hlogX_ge2 : 2 ≤ Real.log X := by
        have := Real.log_le_log (Real.exp_pos 2) hXe2; simpa using this
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [one_div, Real.log_inv] at h; linarith
      have hlogXY_le : Real.log (X + Y) ≤ 2 * Real.log X := by
        have h1 : Real.log (X + Y) ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_mul (by norm_num) (ne_of_gt hX_pos)] at h1; linarith
      have hlogXY_nn : 0 ≤ Real.log (X + Y) := Real.log_nonneg (by linarith)
      have hsqrt_le : Real.sqrt (X + Y) ≤ 2 * X ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        have h1 : Real.sqrt (X + Y) ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt (by linarith)
        have h2 : Real.sqrt (2 * X) = Real.sqrt 2 * Real.sqrt X := Real.sqrt_mul (by norm_num) X
        have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [Real.sqrt_nonneg X]
      have hdiv2 : Real.log (X + Y) / Real.log 2 + 1 ≤ 5 * Real.log X := by
        have h1 : Real.log (X + Y) / Real.log 2 ≤ (2 * Real.log X) / (1 / 2) :=
          div_le_div₀ (by linarith) hlogXY_le (by norm_num) hlog2_ge
        linarith
      have hnum : (Real.log (X + Y)) ^ 2 * (Real.sqrt (X + Y) * (Real.log (X + Y) / Real.log 2 + 1)) ≤
          40 * (Real.log X) ^ 3 * X ^ ((1 : ℝ) / 2) := by
        have h1 : (Real.log (X + Y)) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by nlinarith
        have h2 : Real.sqrt (X + Y) * (Real.log (X + Y) / Real.log 2 + 1) ≤
            (2 * X ^ ((1 : ℝ) / 2)) * (5 * Real.log X) :=
          mul_le_mul hsqrt_le hdiv2 (by positivity) (by positivity)
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hY_pos)
      refine le_trans hdiv (le_of_eq ?_)
      have hrpow_div : X ^ ((1 : ℝ) / 2) / X ^ θ = 1 / X ^ (θ - 1 / 2) := by
        rw [← Real.rpow_sub hX_pos, show (1 : ℝ) / X ^ (θ - 1 / 2) = (X ^ (θ - 1 / 2))⁻¹ from one_div _,
          ← Real.rpow_neg (le_of_lt hX_pos)]
        congr 1; ring
      calc 40 * (Real.log X) ^ 3 * X ^ ((1 : ℝ) / 2) / X ^ θ
          = 40 * (Real.log X) ^ 3 * (X ^ ((1 : ℝ) / 2) / X ^ θ) := by ring
        _ = 40 * ((Real.log X) ^ 3 / X ^ (θ - 1 / 2)) := by rw [hrpow_div]; ring
  -- Step 3: `log q` vs `log X` error `T₃(X) := (1 / Y) * ∑ n ∈ intBlock X Y, ((thetaWindow n - log X * count) / h)^2 → 0`
  -- Since `|(thetaWindow n - log X * count)| ≤ (log 2 / log(X/2)) * psiWindow n` for `X/2 ≤ q ≤ 2X`!
  have hT1_bdd : ∀ᶠ X : ℝ in Filter.atTop,
      (1 / X ^ θ) * ∑ n ∈ intBlock X (X ^ θ), (psiWindow n ⌊X ^ η⌋₊ W a₀ / (⌊X ^ η⌋₊ : ℝ)) ^ 2 ≤
        4 / (Nat.totient W : ℝ) ^ 2 + 2 := by
    have hT1_lt1 := hT1_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hT1_lt1, eventually_ge_atTop (1 : ℝ)] with X hT1X hX1
    set Y := X ^ θ
    set h := ⌊X ^ η⌋₊
    have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by linarith) θ
    have hsq2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v => by
      nlinarith [sq_nonneg (u - v)]
    have hsum_le : ∑ n ∈ intBlock X Y, (psiWindow n h W a₀ / (h : ℝ)) ^ 2 ≤
        2 * ∑ n ∈ intBlock X Y, (psiWindow n h W a₀ / (h : ℝ) - 1 / (Nat.totient W : ℝ)) ^ 2 +
        2 * ((intBlock X Y).card : ℝ) * (1 / (Nat.totient W : ℝ)) ^ 2 := by
      have hpt : ∀ n ∈ intBlock X Y,
          (psiWindow n h W a₀ / (h : ℝ)) ^ 2 ≤
          2 * (psiWindow n h W a₀ / (h : ℝ) - 1 / (Nat.totient W : ℝ)) ^ 2 +
          2 * (1 / (Nat.totient W : ℝ)) ^ 2 := by
        intro n _
        have h1 : psiWindow n h W a₀ / (h : ℝ) =
            (psiWindow n h W a₀ / (h : ℝ) - 1 / (Nat.totient W : ℝ)) + 1 / (Nat.totient W : ℝ) := by ring
        conv_lhs => rw [h1]
        exact hsq2 _ _
      calc _ ≤ ∑ n ∈ intBlock X Y,
              (2 * (psiWindow n h W a₀ / (h : ℝ) - 1 / (Nat.totient W : ℝ)) ^ 2 +
               2 * (1 / (Nat.totient W : ℝ)) ^ 2) := Finset.sum_le_sum hpt
        _ = 2 * ∑ n ∈ intBlock X Y, (psiWindow n h W a₀ / (h : ℝ) - 1 / (Nat.totient W : ℝ)) ^ 2 +
            2 * ((intBlock X Y).card : ℝ) * (1 / (Nat.totient W : ℝ)) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_le : ((intBlock X Y).card : ℝ) ≤ 2 * Y := by
      have hY_ge1 : 1 ≤ Y := Real.one_le_rpow hX1 (le_of_lt hθ0)
      unfold intBlock; rw [Nat.card_Ioc]
      have hmono : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_mono (by linarith)
      rw [Nat.cast_sub hmono]
      linarith [Nat.floor_le (show 0 ≤ X + Y by linarith), Nat.lt_floor_add_one X]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / Y)
    have h2Y : (1 / Y) * (2 * ((intBlock X Y).card : ℝ) * (1 / (Nat.totient W : ℝ)) ^ 2) ≤
        4 / (Nat.totient W : ℝ) ^ 2 := by
      have h1 : (1 / Y) * (2 * ((intBlock X Y).card : ℝ) * (1 / (Nat.totient W : ℝ)) ^ 2) ≤
          (1 / Y) * (2 * (2 * Y) * (1 / (Nat.totient W : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard_le (by norm_num)) (sq_nonneg _)) (by positivity)
      refine le_trans h1 (le_of_eq ?_)
      field_simp [ne_of_gt hY_pos]; ring
    linarith
  have hT3_tendsto : Filter.Tendsto
      (fun X : ℝ => (1 / X ^ θ) * ∑ n ∈ intBlock X (X ^ θ),
        ((Real.log X / (⌊X ^ η⌋₊ : ℝ)) *
          (((Finset.Ico (n - ⌊X ^ η⌋₊) n).filter (fun q => q.Prime ∧ q % W = a₀ % W)).card : ℝ) -
         thetaWindow n ⌊X ^ η⌋₊ W a₀ / (⌊X ^ η⌋₊ : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by
    let B : ℝ := 4 / (Nat.totient W : ℝ) ^ 2 + 2
    have hupper : Filter.Tendsto
        (fun X : ℝ => (Real.log 2 / Real.log (X / 2)) ^ 2 * B) Filter.atTop (nhds 0) := by
      have hlog : Filter.Tendsto (fun X : ℝ => Real.log (X / 2)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      have hdiv : Filter.Tendsto (fun X : ℝ => Real.log 2 / Real.log (X / 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlog
      simpa using (hdiv.pow 2).mul_const B
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hXη_half : ∀ᶠ X : ℝ in Filter.atTop, X ^ η ≤ (1 / 2 : ℝ) * X := by
        have hsub : Filter.Tendsto (fun X : ℝ => X ^ (η - 1)) Filter.atTop (nhds 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < -(η - 1)) |>.congr (fun X => by ring_nf)
        filter_upwards [hsub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
          eventually_ge_atTop (1 : ℝ)] with X hXr hX1
        have hX_pos : 0 < X := by linarith
        have hmul : X ^ η = X ^ (η - 1) * X := by
          rw [← Real.rpow_add_one (ne_of_gt hX_pos)]; congr 1; ring
        rw [hmul]; nlinarith
      filter_upwards [hT1_bdd, hXη_half, eventually_ge_atTop (4 : ℝ)] with X hB hη2 hX4
      set Y := X ^ θ
      set h := ⌊X ^ η⌋₊
      have hX_pos : 0 < X := by linarith
      have hY_pos : 0 < Y := Real.rpow_pos_of_pos hX_pos θ
      have hY_le_X : Y ≤ X := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
      have hlogX2_pos : 0 < Real.log (X / 2) := Real.log_pos (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpt : ∀ n ∈ intBlock X Y,
          ((Real.log X / (h : ℝ)) *
            (((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a₀ % W)).card : ℝ) -
           thetaWindow n h W a₀ / (h : ℝ)) ^ 2 ≤
          (Real.log 2 / Real.log (X / 2)) ^ 2 * (psiWindow n h W a₀ / (h : ℝ)) ^ 2 := by
        intro n hn
        have hnIoc := Finset.mem_Ioc.mp hn
        let S := (Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a₀ % W)
        have hdiff_abs : |Real.log X * (S.card : ℝ) - thetaWindow n h W a₀| ≤
            (Real.log 2 / Real.log (X / 2)) * psiWindow n h W a₀ := by
          have hrew : Real.log X * (S.card : ℝ) - thetaWindow n h W a₀ =
              ∑ q ∈ S, (Real.log X - Real.log (q : ℝ)) := by
            unfold thetaWindow
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hrew]
          have hterm_le : ∀ q ∈ S, |Real.log X - Real.log (q : ℝ)| ≤
              (Real.log 2 / Real.log (X / 2)) * Real.log (q : ℝ) := by
            intro q hq
            have hqIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
            have hq_ge : X / 2 ≤ (q : ℝ) := by
              have hflX : X - 1 < (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
              have hh_le : (h : ℝ) ≤ X ^ η := Nat.floor_le (by positivity)
              have hn_ge : (⌊X⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnIoc.1
              have hq_ge' : (n : ℝ) - (h : ℝ) ≤ (q : ℝ) := by
                have : n - h ≤ q := hqIco.1
                have hnh : h ≤ n := by
                  have : (h : ℝ) ≤ (n : ℝ) := by linarith
                  exact_mod_cast this
                have hcast : ((n - h : ℕ) : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub hnh
                have hleR : ((n - h : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
                linarith
              linarith
            have hq_le : (q : ℝ) ≤ 2 * X := by
              have hqlt : q < n := hqIco.2
              have hnle : (n : ℝ) ≤ X + Y := le_trans (by exact_mod_cast hnIoc.2) (Nat.floor_le (by linarith))
              have hqR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hqlt)
              linarith
            have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
            have habs : |Real.log X - Real.log (q : ℝ)| ≤ Real.log 2 := by
              have hlo : Real.log (X / 2) ≤ Real.log (q : ℝ) := Real.log_le_log (by linarith) hq_ge
              have hhi : Real.log (q : ℝ) ≤ Real.log (2 * X) := Real.log_le_log hq_pos hq_le
              rw [Real.log_div (ne_of_gt hX_pos) (by norm_num)] at hlo
              rw [Real.log_mul (by norm_num) (ne_of_gt hX_pos)] at hhi
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hlogq_ge : Real.log (X / 2) ≤ Real.log (q : ℝ) := Real.log_le_log (by linarith) hq_ge
            have h1 : Real.log 2 ≤ (Real.log 2 / Real.log (X / 2)) * Real.log (q : ℝ) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hlogX2_pos]
              exact mul_le_mul_of_nonneg_left hlogq_ge (le_of_lt hlog2_pos)
            exact le_trans habs h1
          calc |∑ q ∈ S, (Real.log X - Real.log (q : ℝ))|
              ≤ ∑ q ∈ S, |Real.log X - Real.log (q : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ q ∈ S, (Real.log 2 / Real.log (X / 2)) * Real.log (q : ℝ) := Finset.sum_le_sum hterm_le
            _ = (Real.log 2 / Real.log (X / 2)) * thetaWindow n h W a₀ := by
                rw [← Finset.mul_sum]; rfl
            _ ≤ (Real.log 2 / Real.log (X / 2)) * psiWindow n h W a₀ := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [psiWindow_eq_theta_add_pp]
                have hpp_nn : 0 ≤ ppWindow n h W a₀ :=
                  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
                linarith
        by_cases hh0 : (h : ℝ) = 0
        · simp [hh0]
        · have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg h) (Ne.symm hh0)
          have hdiv_abs : |(Real.log X / (h : ℝ)) * (S.card : ℝ) - thetaWindow n h W a₀ / (h : ℝ)| ≤
              (Real.log 2 / Real.log (X / 2)) * (psiWindow n h W a₀ / (h : ℝ)) := by
            have heq : (Real.log X / (h : ℝ)) * (S.card : ℝ) - thetaWindow n h W a₀ / (h : ℝ) =
                (Real.log X * (S.card : ℝ) - thetaWindow n h W a₀) / (h : ℝ) := by ring
            rw [heq, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
            have hrhs : (Real.log 2 / Real.log (X / 2)) * (psiWindow n h W a₀ / (h : ℝ)) * (h : ℝ) =
                (Real.log 2 / Real.log (X / 2)) * psiWindow n h W a₀ := by field_simp [hh0]
            rwa [hrhs]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv_abs 2
          rwa [sq_abs, mul_pow] at hsq
      have hsum_le : ∑ n ∈ intBlock X Y,
          ((Real.log X / (h : ℝ)) *
            (((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a₀ % W)).card : ℝ) -
           thetaWindow n h W a₀ / (h : ℝ)) ^ 2 ≤
          (Real.log 2 / Real.log (X / 2)) ^ 2 * ∑ n ∈ intBlock X Y, (psiWindow n h W a₀ / (h : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / Y)
      have hswap : (1 / Y) * ((Real.log 2 / Real.log (X / 2)) ^ 2 *
          ∑ n ∈ intBlock X Y, (psiWindow n h W a₀ / (h : ℝ)) ^ 2) =
          (Real.log 2 / Real.log (X / 2)) ^ 2 *
          ((1 / Y) * ∑ n ∈ intBlock X Y, (psiWindow n h W a₀ / (h : ℝ)) ^ 2) := by ring
      rw [hswap] at hmul
      exact le_trans hmul (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  -- Step 4: Combine `T₁`, `T₂`, `T₃` using `(u + v + w)^2 ≤ 3 u^2 + 3 v^2 + 3 w^2`!
  have hsum3 : Filter.Tendsto (fun X : ℝ =>
      3 * ((1 / X ^ θ) * ∑ n ∈ intBlock X (X ^ θ),
        ((Real.log X / (⌊X ^ η⌋₊ : ℝ)) *
          (((Finset.Ico (n - ⌊X ^ η⌋₊) n).filter (fun q => q.Prime ∧ q % W = a₀ % W)).card : ℝ) -
         thetaWindow n ⌊X ^ η⌋₊ W a₀ / (⌊X ^ η⌋₊ : ℝ)) ^ 2) +
      3 * ((1 / X ^ θ) * ∑ n ∈ intBlock X (X ^ θ),
        (ppWindow n ⌊X ^ η⌋₊ W a₀ / (⌊X ^ η⌋₊ : ℝ)) ^ 2) +
      3 * ((1 / X ^ θ) * ∑ n ∈ intBlock X (X ^ θ),
        (psiWindow n ⌊X ^ η⌋₊ W a₀ / (⌊X ^ η⌋₊ : ℝ) - 1 / (Nat.totient W : ℝ)) ^ 2))
      Filter.atTop (nhds 0) := by
    simpa using ((hT3_tendsto.const_mul 3).add (hT2_tendsto.const_mul 3)).add (hT1_tendsto.const_mul 3)
  refine squeeze_zero' ?_ ?_ hsum3
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    set Y := X ^ θ
    set h := ⌊X ^ η⌋₊
    have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by linarith) θ
    have hsq3 : ∀ u v z : ℝ, (u - v + z) ^ 2 ≤ 3 * u ^ 2 + 3 * v ^ 2 + 3 * z ^ 2 := fun u v z => by
      nlinarith [sq_nonneg (u + v), sq_nonneg (v + z), sq_nonneg (z - u)]
    have hsum_le : ∑ n ∈ intBlock X Y,
        ((Real.log X / (h : ℝ)) *
          (((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
         1 / (Nat.totient W : ℝ)) ^ 2 ≤
        3 * ∑ n ∈ intBlock X Y,
          ((Real.log X / (h : ℝ)) *
            (((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a₀ % W)).card : ℝ) -
           thetaWindow n h W a₀ / (h : ℝ)) ^ 2 +
        3 * ∑ n ∈ intBlock X Y, (ppWindow n h W a₀ / (h : ℝ)) ^ 2 +
        3 * ∑ n ∈ intBlock X Y, (psiWindow n h W a₀ / (h : ℝ) - 1 / (Nat.totient W : ℝ)) ^ 2 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro n _
      rw [← ha₀_mod]
      have hsplit : (Real.log X / (h : ℝ)) *
            (((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a₀ % W)).card : ℝ) -
           1 / (Nat.totient W : ℝ) =
          ((Real.log X / (h : ℝ)) *
            (((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a₀ % W)).card : ℝ) -
           thetaWindow n h W a₀ / (h : ℝ)) -
          (ppWindow n h W a₀ / (h : ℝ)) +
          (psiWindow n h W a₀ / (h : ℝ) - 1 / (Nat.totient W : ℝ)) := by
        rw [psiWindow_eq_theta_add_pp, add_div]; ring
      rw [hsplit]
      exact hsq3 _ _ _
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / Y)
    linarith

/-- **Release-1 Root 2 (proved):** Prachar GRH corollary for `1 - θ < η < θ`. -/
theorem goldbachSmallSummand_of_pracharMeanSquare_proved
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η)
    (hηlo : 1 - θ < η) (hηθ : η < θ)
    (hPrachar : PracharMeanSquare)
    (hU2 : ShortGowersU2Uniformity) :
    Filter.Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) ⌊X ^ η⌋₊)
      Filter.atTop (nhds goldbachConst) ∧
    Filter.Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ θ) ⌊X ^ η⌋₊ : ℝ) / X ^ θ)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun X : ℝ =>
        blockL2Sq X (X ^ θ) fun n =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
            (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n)
      Filter.atTop (nhds 0) :=
  goldbachSmallSummand_asymptotic_of_windowAndU2_proved hθ0 hθ1 hη0 hηθ
    (pracharMeanSquare_implies_backwardWindowMeanSquare hθ0 hθ1 hη0 hηlo hηθ hPrachar)
    hU2

end Goldbach
