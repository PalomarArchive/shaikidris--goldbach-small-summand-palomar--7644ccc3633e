module
public import Goldbach.SingularSeries
public import Goldbach.Sieve.PrimePairRealBlocks
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic
@[expose] public section

/-!
# Appendix B: `U²`-Norm Convolution Comparison via Two-Residue Selberg Sieve (G1-T4)

Proves that under `ShortGowersU2Uniformity`, for every fixed `0 < θ ≤ 1` and `0 < η < θ`
and every `ε > 0`, there exists `w₀ ≥ 4` such that for all `w ≥ w₀`, eventually as `X → ∞`,
the normalized block `L²` discrepancy between the log-weighted small-summand count
`logGoldbachCount h N = log h * G(N; h)` and the `W`-rough model `roughModelCount h w N`
is strictly less than `ε`.
-/

namespace Goldbach

open Filter Finset

/-- The `W`-rough model count `B_w(N)` for `W = primorial w`. -/
noncomputable def roughModelCount (h w N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 h,
    (if Nat.Coprime j (primorial w) then
      (primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)
     else 0) *
    (if j ≤ N ∧ Nat.Prime (N - j) then 1 else 0)

/-- The log-weighted small-summand Goldbach count `log h * G(N; h)`. -/
noncomputable def logGoldbachCount (h N : ℕ) : ℝ :=
  Real.log (h : ℝ) * (smallGoldbachCount h N : ℝ)

theorem logGoldbachCount_sub_roughModelCount (h w N : ℕ) :
    logGoldbachCount h N - roughModelCount h w N =
      ∑ j ∈ Finset.Icc 1 h,
        smallSummandError h w (j : ℤ) * (if j ≤ N ∧ Nat.Prime (N - j) then 1 else 0) := by
  unfold logGoldbachCount roughModelCount smallGoldbachCount
  have hlog_eq : Real.log (h : ℝ) *
      (((oddPrimesUpTo h).filter fun p => p ≤ N ∧ Nat.Prime (N - p)).card : ℝ) =
      ∑ j ∈ Finset.Icc 1 h,
        (if j ∈ oddPrimesUpTo h then Real.log (h : ℝ) else 0) *
        (if j ≤ N ∧ Nat.Prime (N - j) then 1 else 0) := by
    have hsub : oddPrimesUpTo h ⊆ Finset.Icc 1 h := by
      intro p hp
      have hpIcc := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_Icc] at hpIcc ⊢
      omega
    have hsum1 : ∑ j ∈ Finset.Icc 1 h,
        (if j ∈ oddPrimesUpTo h then Real.log (h : ℝ) else 0) *
        (if j ≤ N ∧ Nat.Prime (N - j) then 1 else 0) =
        ∑ j ∈ (oddPrimesUpTo h).filter (fun p => p ≤ N ∧ Nat.Prime (N - p)), Real.log (h : ℝ) := by
      have h1 : ∀ j, (if j ∈ oddPrimesUpTo h then Real.log (h : ℝ) else 0) *
          (if j ≤ N ∧ Nat.Prime (N - j) then 1 else 0) =
          if j ∈ oddPrimesUpTo h then
            (if j ≤ N ∧ Nat.Prime (N - j) then Real.log (h : ℝ) else 0)
          else 0 := by
        intro j; split_ifs <;> ring
      simp_rw [h1, ← Finset.sum_filter]
      have hflt : (Finset.Icc 1 h).filter (· ∈ oddPrimesUpTo h) = oddPrimesUpTo h := by
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hflt, Finset.sum_filter]
    rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hlog_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjh : j ≤ h := (Finset.mem_Icc.mp hj).2
  unfold smallSummandError
  have hcond : (1 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (h : ℤ) := ⟨by exact_mod_cast hj1, by exact_mod_cast hjh⟩
  simp only [hcond, and_self, ↓reduceIte, Int.toNat_natCast]
  ring

/-- Prime indicator supported on the enlarged block `intBlock (X - h) (Y + h)`. -/
noncomputable def enlargedPrimeInd (X Y : ℝ) (h q : ℕ) : ℝ :=
  if q ∈ intBlock (X - (h : ℝ)) (Y + (h : ℝ)) ∧ q.Prime then 1 else 0

/-- Shifted prime-pair count inside the enlarged block `intBlock (X - h) (Y + h)`. -/
noncomputable def enlargedPairCount (X Y : ℝ) (h : ℕ) (d : ℤ) : ℝ :=
  ∑ q ∈ intBlock (X - (h : ℝ)) (Y + (h : ℝ)),
    if q.Prime ∧ 0 ≤ (q : ℤ) + d ∧
       ((q : ℤ) + d).toNat ∈ intBlock (X - (h : ℝ)) (Y + (h : ℝ)) ∧
       ((q : ℤ) + d).toNat.Prime
    then (1 : ℝ) else 0

theorem enlargedPairCount_nonneg (X Y : ℝ) (h : ℕ) (d : ℤ) :
    0 ≤ enlargedPairCount X Y h d := by
  unfold enlargedPairCount
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Pointwise identity: on `intBlock X Y`, the convolution difference equals the convolution
against `enlargedPrimeInd X Y h`. -/
theorem convErr_eq_enlarged {X Y : ℝ} {h w N : ℕ}
    (hXh : (h : ℝ) ≤ X) (hN : N ∈ intBlock X Y) :
    logGoldbachCount h N - roughModelCount h w N =
      ∑ j ∈ Finset.Icc 1 h,
        smallSummandError h w (j : ℤ) * enlargedPrimeInd X Y h (N - j) := by
  rw [logGoldbachCount_sub_roughModelCount]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjh : j ≤ h := (Finset.mem_Icc.mp hj).2
  have hNIoc := Finset.mem_Ioc.mp hN
  have hh_le_fl : h ≤ ⌊X⌋₊ := Nat.le_floor hXh
  have hjN : j ≤ N := by omega
  have hmemJ : N - j ∈ intBlock (X - (h : ℝ)) (Y + (h : ℝ)) := by
    unfold intBlock
    rw [Finset.mem_Ioc]
    have hfl_sub : ⌊X - (h : ℝ)⌋₊ = ⌊X⌋₊ - h := by
      have h1 : X - (h : ℝ) + (h : ℝ) = X := by ring
      have h2 := Nat.floor_add_natCast (show 0 ≤ X - (h : ℝ) by linarith) h
      rw [h1] at h2
      omega
    have hfl_add : (X - (h : ℝ)) + (Y + (h : ℝ)) = X + Y := by ring
    rw [hfl_sub, hfl_add]
    omega
  unfold enlargedPrimeInd
  simp only [hjN, true_and, hmemJ]

/-- Discrete convolution energy bound:
`∑_{N ∈ evenBlock X Y} (G_log(N) - B_w(N))^2 ≤ ∑_{d ∈ Icc (-h) h} autocorr f h d * enlargedPairCount X Y h d`. -/
theorem sum_evenBlock_convErr_sq_le {X Y : ℝ} {h w : ℕ}
    (hXh : (h : ℝ) ≤ X) (hY : 0 ≤ Y) :
    ∑ N ∈ evenBlock X Y, (logGoldbachCount h N - roughModelCount h w N) ^ 2 ≤
      ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        autocorr (smallSummandError h w) h d * enlargedPairCount X Y h d := by
  let J := intBlock (X - (h : ℝ)) (Y + (h : ℝ))
  let M := ⌊X + Y⌋₊ + h
  have heven_sub : evenBlock X Y ⊆ Finset.Icc 0 M := by
    intro N hN
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le N, by omega⟩
  have hstep1 : ∑ N ∈ evenBlock X Y, (logGoldbachCount h N - roughModelCount h w N) ^ 2 ≤
      ∑ N ∈ Finset.Icc 0 M,
        (∑ j ∈ Finset.Icc 1 h, smallSummandError h w (j : ℤ) * enlargedPrimeInd X Y h (N - j)) ^ 2 := by
    have hcongr : ∑ N ∈ evenBlock X Y, (logGoldbachCount h N - roughModelCount h w N) ^ 2 =
        ∑ N ∈ evenBlock X Y,
          (∑ j ∈ Finset.Icc 1 h, smallSummandError h w (j : ℤ) * enlargedPrimeInd X Y h (N - j)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro N hN
      rw [convErr_eq_enlarged hXh (Finset.mem_filter.mp hN).1]
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg heven_sub fun _ _ _ => sq_nonneg _
  refine le_trans hstep1 (le_of_eq ?_)
  -- Expand the square and swap the `N` sum inside
  have hexp : ∑ N ∈ Finset.Icc 0 M,
      (∑ j ∈ Finset.Icc 1 h, smallSummandError h w (j : ℤ) * enlargedPrimeInd X Y h (N - j)) ^ 2 =
      ∑ j₁ ∈ Finset.Icc 1 h, ∑ j₂ ∈ Finset.Icc 1 h,
        smallSummandError h w (j₁ : ℤ) * smallSummandError h w (j₂ : ℤ) *
          ∑ N ∈ Finset.Icc 0 M,
            if j₁ ≤ N ∧ j₂ ≤ N then enlargedPrimeInd X Y h (N - j₁) * enlargedPrimeInd X Y h (N - j₂) else 0 := by
    -- Wait: if `N < j₁`, `N - j₁ = 0 ∉ J` (since `0 ∉ Ioc ⌊X - h⌋₊ ...`!), so `enlargedPrimeInd X Y h 0 = 0`!
    have hzero : enlargedPrimeInd X Y h 0 = 0 := by
      unfold enlargedPrimeInd intBlock
      simp
    have hterm : ∀ N : ℕ,
        (∑ j ∈ Finset.Icc 1 h, smallSummandError h w (j : ℤ) * enlargedPrimeInd X Y h (N - j)) ^ 2 =
        ∑ j₁ ∈ Finset.Icc 1 h, ∑ j₂ ∈ Finset.Icc 1 h,
          smallSummandError h w (j₁ : ℤ) * smallSummandError h w (j₂ : ℤ) *
            (if j₁ ≤ N ∧ j₂ ≤ N then
              enlargedPrimeInd X Y h (N - j₁) * enlargedPrimeInd X Y h (N - j₂)
             else 0) := by
      intro N
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro j₁ _
      apply Finset.sum_congr rfl; intro j₂ _
      split_ifs with hle
      · ring
      · have hnot : ¬ (j₁ ≤ N) ∨ ¬ (j₂ ≤ N) := not_and_or.mp hle
        rcases hnot with h1 | h2
        · have : N - j₁ = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [this, hzero]; ring
        · have : N - j₂ = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [this, hzero]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j₂ _
    rw [Finset.mul_sum]
  rw [hexp]
  -- Evaluate the inner `N` sum as `enlargedPairCount X Y h ((j₂ : ℤ) - (j₁ : ℤ))`
  have hinner : ∀ j₁ ∈ Finset.Icc 1 h, ∀ j₂ ∈ Finset.Icc 1 h,
      (∑ N ∈ Finset.Icc 0 M,
        if j₁ ≤ N ∧ j₂ ≤ N then
          enlargedPrimeInd X Y h (N - j₁) * enlargedPrimeInd X Y h (N - j₂)
        else 0) =
      enlargedPairCount X Y h ((j₂ : ℤ) - (j₁ : ℤ)) := by
    intro j₁ hj₁ j₂ hj₂
    have hj1h : j₁ ≤ h := (Finset.mem_Icc.mp hj₁).2
    have hj2h : j₂ ≤ h := (Finset.mem_Icc.mp hj₂).2
    have hfl_add : (X - (h : ℝ)) + (Y + (h : ℝ)) = X + Y := by ring
    -- Biject `{N ∈ Icc 0 M | j₁ ≤ N ∧ j₂ ≤ N ∧ (N - j₂) ∈ J ∧ ...}` with `{q ∈ J | ...}` via `N ↦ N - j₂`
    rw [← Finset.sum_filter]
    unfold enlargedPairCount
    rw [← Finset.sum_filter]
    have hrew1 : ∑ N ∈ (Finset.Icc 0 M).filter (fun N => j₁ ≤ N ∧ j₂ ≤ N),
        enlargedPrimeInd X Y h (N - j₁) * enlargedPrimeInd X Y h (N - j₂) =
        ∑ N ∈ (Finset.Icc 0 M).filter (fun N => j₁ ≤ N ∧ j₂ ≤ N ∧
          (N - j₁) ∈ J ∧ (N - j₁).Prime ∧ (N - j₂) ∈ J ∧ (N - j₂).Prime), (1 : ℝ) := by
      have hite : ∀ N, enlargedPrimeInd X Y h (N - j₁) * enlargedPrimeInd X Y h (N - j₂) =
          if (N - j₁) ∈ J ∧ (N - j₁).Prime ∧ (N - j₂) ∈ J ∧ (N - j₂).Prime then (1 : ℝ) else 0 := by
        intro N; unfold enlargedPrimeInd
        by_cases h1 : (N - j₁) ∈ J ∧ (N - j₁).Prime <;> by_cases h2 : (N - j₂) ∈ J ∧ (N - j₂).Prime <;>
          simp [J, h1, h2]
      simp_rw [hite, ← Finset.sum_filter, Finset.filter_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext N; simp only [Finset.mem_filter]; tauto
    rw [hrew1]
    refine Finset.sum_bij (fun N _ => N - j₂) ?_ ?_ ?_ ?_
    · intro N hN
      have ⟨hNIcc, hj1N, hj2N, hNj1J, hNj1P, hNj2J, hNj2P⟩ := Finset.mem_filter.mp hN
      have hadd_eq : ((N - j₂ : ℕ) : ℤ) + ((j₂ : ℤ) - (j₁ : ℤ)) = ((N - j₁ : ℕ) : ℤ) := by
        rw [Nat.cast_sub hj2N, Nat.cast_sub hj1N]; ring
      refine Finset.mem_filter.mpr ⟨hNj2J, hNj2P, ?_, ?_, ?_⟩
      · rw [hadd_eq]; exact Int.natCast_nonneg _
      · rw [hadd_eq, Int.toNat_natCast]; exact hNj1J
      · rw [hadd_eq, Int.toNat_natCast]; exact hNj1P
    · intro N₁ hN₁ N₂ hN₂ heq
      have h1 := (Finset.mem_filter.mp hN₁).2.2.1
      have h2 := (Finset.mem_filter.mp hN₂).2.2.1
      omega
    · intro q hq
      have ⟨hqJ, hqP, hqd_nn, hqdJ, hqdP⟩ := Finset.mem_filter.mp hq
      have hq_le : q ≤ ⌊X + Y⌋₊ := by
        have := (Finset.mem_Ioc.mp hqJ).2
        rwa [hfl_add] at this
      let N := q + j₂
      have hN_le : N ≤ M := by dsimp [N, M]; omega
      have hj2N : j₂ ≤ N := Nat.le_add_left j₂ q
      have hj1N : j₁ ≤ N := by
        have : (0 : ℤ) ≤ (q : ℤ) + ((j₂ : ℤ) - (j₁ : ℤ)) := hqd_nn
        dsimp [N]; omega
      have hsub1 : N - j₁ = ((q : ℤ) + ((j₂ : ℤ) - (j₁ : ℤ))).toNat := by
        have hEqZ : ((N - j₁ : ℕ) : ℤ) = (q : ℤ) + ((j₂ : ℤ) - (j₁ : ℤ)) := by
          rw [Nat.cast_sub hj1N]; dsimp [N]; push_cast; ring
        apply Int.ofNat.inj
        change ((N - j₁ : ℕ) : ℤ) = (((q : ℤ) + ((j₂ : ℤ) - (j₁ : ℤ))).toNat : ℤ)
        rw [hEqZ, Int.toNat_of_nonneg hqd_nn]
      have hsub2 : N - j₂ = q := Nat.add_sub_cancel q j₂
      refine ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le N, hN_le⟩,
        hj1N, hj2N, hsub1 ▸ hqdJ, hsub1 ▸ hqdP, hsub2 ▸ hqJ, hsub2 ▸ hqP⟩, hsub2⟩
    · intro _ _; rfl
  -- Now re-index `∑ j₁ ∈ Icc 1 h, ∑ j₂ ∈ Icc 1 h` by `d = (j₂ : ℤ) - (j₁ : ℤ)`
  have hsum_eq : ∑ j₁ ∈ Finset.Icc 1 h, ∑ j₂ ∈ Finset.Icc 1 h,
      smallSummandError h w (j₁ : ℤ) * smallSummandError h w (j₂ : ℤ) *
        (∑ N ∈ Finset.Icc 0 M,
          if j₁ ≤ N ∧ j₂ ≤ N then
            enlargedPrimeInd X Y h (N - j₁) * enlargedPrimeInd X Y h (N - j₂)
          else 0) =
      ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        autocorr (smallSummandError h w) h d * enlargedPairCount X Y h d := by
    have h1 : ∑ j₁ ∈ Finset.Icc 1 h, ∑ j₂ ∈ Finset.Icc 1 h,
        smallSummandError h w (j₁ : ℤ) * smallSummandError h w (j₂ : ℤ) *
          (∑ N ∈ Finset.Icc 0 M,
            if j₁ ≤ N ∧ j₂ ≤ N then
              enlargedPrimeInd X Y h (N - j₁) * enlargedPrimeInd X Y h (N - j₂)
            else 0) =
        ∑ j₁ ∈ Finset.Icc 1 h, ∑ j₂ ∈ Finset.Icc 1 h,
          smallSummandError h w (j₁ : ℤ) * smallSummandError h w (j₂ : ℤ) *
            enlargedPairCount X Y h ((j₂ : ℤ) - (j₁ : ℤ)) := by
      apply Finset.sum_congr rfl; intro j₁ hj₁
      apply Finset.sum_congr rfl; intro j₂ hj₂
      rw [hinner j₁ hj₁ j₂ hj₂]
    rw [h1]
    -- Expand `autocorr` on the RHS and swap sums
    have hrhs : ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        autocorr (smallSummandError h w) h d * enlargedPairCount X Y h d =
        ∑ j₁ ∈ Finset.Icc (1 : ℤ) (h : ℤ), ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          smallSummandError h w j₁ * smallSummandError h w (j₁ + d) * enlargedPairCount X Y h d := by
      unfold autocorr
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hrhs]
    -- Reindex `j₁ ∈ Icc 1 h` (ℕ) to `j₁ ∈ Icc (1 : ℤ) (h : ℤ)`
    refine Finset.sum_bij (fun j₁ _ => (j₁ : ℤ)) ?_ ?_ ?_ ?_
    · intro j₁ hj₁
      have ⟨h1', h2'⟩ := Finset.mem_Icc.mp hj₁
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
    · intro a _ b _ heq; exact_mod_cast heq
    · intro j₁ hj₁
      have ⟨h1', h2'⟩ := Finset.mem_Icc.mp hj₁
      exact ⟨j₁.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j₁ hj₁
      have ⟨hj1_1, hj1_h⟩ := Finset.mem_Icc.mp hj₁
      -- Reindex `j₂ ∈ Icc 1 h` to `d = j₂ - j₁ ∈ Icc (-h) h` (other `d` give `smallSummandError h w (j₁ + d) = 0`)
      have hzero_out : ∀ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
          ¬ (1 ≤ (j₁ : ℤ) + d ∧ (j₁ : ℤ) + d ≤ (h : ℤ)) →
          smallSummandError h w (j₁ : ℤ) * smallSummandError h w ((j₁ : ℤ) + d) *
            enlargedPairCount X Y h d = 0 := by
        intro d _ hnot
        unfold smallSummandError
        simp [hnot]
      symm
      rw [← Finset.sum_filter_of_ne (p := fun d => 1 ≤ (j₁ : ℤ) + d ∧ (j₁ : ℤ) + d ≤ (h : ℤ))
        (fun d hd hne => by by_contra hnot; exact hne (hzero_out d hd hnot))]
      refine Finset.sum_bij (fun d _ => ((j₁ : ℤ) + d).toNat) ?_ ?_ ?_ ?_
      · intro d hd
        have ⟨_, h1', h2'⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1' := (Finset.mem_filter.mp hd₁).2.1
        have h2' := (Finset.mem_filter.mp hd₂).2.1
        omega
      · intro j₂ hj₂
        have ⟨hj2_1, hj2_h⟩ := Finset.mem_Icc.mp hj₂
        refine ⟨(j₂ : ℤ) - (j₁ : ℤ),
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩,
          by omega⟩
      · intro d hd
        have h1' := (Finset.mem_filter.mp hd).2.1
        have heq1 : (((((j₁ : ℤ) + d).toNat : ℕ) : ℤ)) = (j₁ : ℤ) + d := by omega
        rw [heq1, add_sub_cancel_left]
  exact hsum_eq

/-- Compatibility of `Goldbach.Sieve.singularFactor` with `Goldbach.singularFactor`. -/
theorem sieve_singularFactor_eq (k : ℕ) :
    Goldbach.Sieve.singularFactor k = singularFactor k := rfl

/-- Off-diagonal bound: `enlargedPairCount X Y h d ≤ (coveredBySingleShift (X - h) (Y + h) d).card`. -/
theorem enlargedPairCount_le_coveredBySingleShift (X Y : ℝ) (h : ℕ) (d : ℤ) :
    enlargedPairCount X Y h d ≤
      ((Goldbach.Sieve.coveredBySingleShift (X - (h : ℝ)) (Y + (h : ℝ)) d).card : ℝ) := by
  unfold enlargedPairCount Goldbach.Sieve.coveredBySingleShift Goldbach.Sieve.primesInBlock
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro q hq
  have ⟨hqJ, hqP, hqd_nn, _, hqdP⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqJ, hqP⟩, hqd_nn, hqdP⟩

/-- Sum of `(singularFactor k)^2` over `1 ≤ k ≤ h` is at most `(exp 18 + 2400) * h` for all `h ≥ 1`. -/
theorem sum_singularFactor_sq_Icc_le {h : ℕ} (hh : 1 ≤ h) :
    ∑ k ∈ Finset.Icc 1 h, singularFactor k ^ 2 ≤ (Real.exp 18 + 2400) * (h : ℝ) := by
  have h1 : singularFactor 1 ^ 2 = 1 := by simp [singularFactor]
  have hsplit : Finset.Icc 1 h = insert 1 (Finset.Icc 2 h) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), h1]
  have hsub : Finset.Icc 2 h ⊆ intBlock 1 (h : ℝ) := by
    intro k hk
    have ⟨hk2, hkh⟩ := Finset.mem_Icc.mp hk
    unfold intBlock
    rw [Finset.mem_Ioc]
    have hf1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    have hf2 : ⌊(1 : ℝ) + (h : ℝ)⌋₊ = 1 + h := by
      have := Nat.floor_natCast (R := ℝ) (1 + h)
      push_cast at this; exact this
    rw [hf1, hf2]; omega
  have hsum2 : ∑ k ∈ Finset.Icc 2 h, singularFactor k ^ 2 ≤
      ∑ k ∈ intBlock 1 (h : ℝ), singularFactor k ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hb := sum_singularFactor_sq_intBlock_le (X := 1) (Y := (h : ℝ)) le_rfl (Nat.cast_nonneg h)
  -- Elementary bound `(1 + log(1 + h))^4 ≤ 512 * h` for `h ≥ 1` via `t = (1 + h)^(1/4)`
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hpos : (0 : ℝ) < 1 + (h : ℝ) := by linarith
  set t : ℝ := (1 + (h : ℝ)) ^ ((1 : ℝ) / 4)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hpos _
  have ht4 : t ^ 4 = 1 + (h : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos)]
    norm_num
  have hlog_t : Real.log (1 + (h : ℝ)) = 4 * Real.log t := by
    rw [← ht4, Real.log_pow]; ring
  have hlog_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have h1log_le : 1 + Real.log (1 + (h : ℝ)) ≤ 4 * t := by linarith
  have h1log_nn : 0 ≤ 1 + Real.log (1 + (h : ℝ)) := by
    have : 0 ≤ Real.log (1 + (h : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hpow4 : (1 + Real.log (1 + (h : ℝ))) ^ 4 ≤ 256 * (1 + (h : ℝ)) := by
    have hp := pow_le_pow_left₀ h1log_nn h1log_le 4
    have h4t : (4 * t) ^ 4 = 256 * t ^ 4 := by ring
    rw [h4t, ht4] at hp
    exact hp
  linarith

/-- Diagonal (`d = 0`) bound:
`autocorr (smallSummandError h w) h 0 * enlargedPairCount X Y h 0 ≤
  2 * h * ((Real.log h)^2 + (W / φ(W))^2) * (Y + h + 2)`. -/
theorem diag_term_le {X Y : ℝ} {h w : ℕ} (hXh : (h : ℝ) ≤ X) (hY : 0 ≤ Y) :
    autocorr (smallSummandError h w) h 0 * enlargedPairCount X Y h 0 ≤
      2 * (h : ℝ) * ((Real.log (h : ℝ)) ^ 2 +
        ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) ^ 2) * (Y + (h : ℝ) + 2) := by
  have hauto_nn : 0 ≤ autocorr (smallSummandError h w) h 0 := by
    unfold autocorr
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [add_zero]; exact mul_self_nonneg _
  have hauto_le : autocorr (smallSummandError h w) h 0 ≤
      2 * (h : ℝ) * ((Real.log (h : ℝ)) ^ 2 +
        ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) ^ 2) := by
    unfold autocorr
    have hterm : ∀ j ∈ Finset.Icc (1 : ℤ) (h : ℤ),
        smallSummandError h w j * smallSummandError h w (j + 0) ≤
        2 * ((Real.log (h : ℝ)) ^ 2 +
          ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) ^ 2) := by
      intro j hj
      rw [add_zero, ← sq]
      have ⟨hj1, hjh⟩ := Finset.mem_Icc.mp hj
      unfold smallSummandError
      simp only [hj1, hjh, and_self, ↓reduceIte]
      have hsq2 : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
        nlinarith [sq_nonneg (a + b)]
      have h1 := hsq2 (if j.toNat ∈ oddPrimesUpTo h then Real.log (h : ℝ) else 0)
        (if Nat.Coprime j.toNat (primorial w) then
          (primorial w : ℝ) / (Nat.totient (primorial w) : ℝ) else 0)
      have ha : (if j.toNat ∈ oddPrimesUpTo h then Real.log (h : ℝ) else 0) ^ 2 ≤ (Real.log (h : ℝ)) ^ 2 := by
        split_ifs
        · exact le_rfl
        · rw [zero_pow (by norm_num)]; exact sq_nonneg _
      have hb : (if Nat.Coprime j.toNat (primorial w) then
          (primorial w : ℝ) / (Nat.totient (primorial w) : ℝ) else 0) ^ 2 ≤
          ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) ^ 2 := by
        split_ifs
        · exact le_rfl
        · rw [zero_pow (by norm_num)]; exact sq_nonneg _
      linarith
    calc ∑ j ∈ Finset.Icc (1 : ℤ) (h : ℤ),
          smallSummandError h w j * smallSummandError h w (j + 0)
        ≤ ∑ _j ∈ Finset.Icc (1 : ℤ) (h : ℤ),
            2 * ((Real.log (h : ℝ)) ^ 2 +
              ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (1 : ℤ) (h : ℤ)).card : ℝ) *
            (2 * ((Real.log (h : ℝ)) ^ 2 +
              ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) ^ 2)) := by
          simp [nsmul_eq_mul]
      _ = 2 * (h : ℝ) * ((Real.log (h : ℝ)) ^ 2 +
            ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) ^ 2) := by
          have hcard : ((Finset.Icc (1 : ℤ) (h : ℤ)).card : ℝ) = (h : ℝ) := by
            rw [Int.card_Icc]
            have : (h : ℤ) + 1 - 1 = (h : ℤ) := by ring
            rw [this, Int.toNat_natCast]
          rw [hcard]; ring
  have hpair_le : enlargedPairCount X Y h 0 ≤ Y + (h : ℝ) + 2 := by
    unfold enlargedPairCount
    calc ∑ q ∈ intBlock (X - (h : ℝ)) (Y + (h : ℝ)),
          (if q.Prime ∧ 0 ≤ (q : ℤ) + 0 ∧
              ((q : ℤ) + 0).toNat ∈ intBlock (X - (h : ℝ)) (Y + (h : ℝ)) ∧
              ((q : ℤ) + 0).toNat.Prime
           then (1 : ℝ) else 0)
        ≤ ∑ _q ∈ intBlock (X - (h : ℝ)) (Y + (h : ℝ)), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = ((intBlock (X - (h : ℝ)) (Y + (h : ℝ))).card : ℝ) := by simp
      _ ≤ Y + (h : ℝ) + 2 := by
          unfold intBlock
          rw [Nat.card_Ioc]
          have hmono : ⌊X - (h : ℝ)⌋₊ ≤ ⌊(X - (h : ℝ)) + (Y + (h : ℝ))⌋₊ :=
            Nat.floor_mono (by linarith)
          rw [Nat.cast_sub hmono]
          have h1 := Nat.floor_le (show 0 ≤ (X - (h : ℝ)) + (Y + (h : ℝ)) by linarith)
          have h2 := Nat.lt_floor_add_one (X - (h : ℝ))
          linarith
  exact mul_le_mul hauto_le hpair_le (enlargedPairCount_nonneg X Y h 0) (by positivity)

/-- **Appendix B Main Theorem (`G1-T4`):**
Under `ShortGowersU2Uniformity`, for every fixed `0 < θ ≤ 1`, `0 < η < θ`, and `ε > 0`,
there exists `w₀ ≥ 4` such that for all `w ≥ w₀`, eventually as `X → ∞`:
`blockL2Sq X (X^θ) (fun N => (Real.log X / ⌊X^η⌋₊) * (logGoldbachCount ⌊X^η⌋₊ N - roughModelCount ⌊X^η⌋₊ w N)) < ε`. -/
theorem blockL2Sq_logGoldbach_sub_roughModel_small
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηθ : η < θ)
    (hU2 : ShortGowersU2Uniformity) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, 4 ≤ w₀ ∧ ∀ w : ℕ, w₀ ≤ w →
      ∀ᶠ X : ℝ in Filter.atTop,
        blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / (⌊X ^ η⌋₊ : ℝ)) *
            (logGoldbachCount ⌊X ^ η⌋₊ N - roughModelCount ⌊X ^ η⌋₊ w N)) < ε := by
  rcases hU2 with ⟨c, C₀, hc_pos, hC₀_pos, hU2_bound⟩
  obtain ⟨T_sieve, hSieve⟩ := Goldbach.Sieve.real_blocks_all_integer_shifts
  -- Off-diagonal constant: `K_off := √C₀ * √(2 * (Real.exp 18 + 2400)) * (32784 / θ^2)`
  let K_off : ℝ := Real.sqrt C₀ * Real.sqrt (2 * (Real.exp 18 + 2400)) * (32784 / θ ^ 2)
  have hK_off_pos : 0 < K_off := by
    dsimp [K_off]
    have h1 : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀_pos
    have h2 : 0 < Real.sqrt (2 * (Real.exp 18 + 2400)) := Real.sqrt_pos.mpr (by positivity)
    have h3 : 0 < 32784 / θ ^ 2 := by positivity
    positivity
  -- Choose `w₀ ≥ 4` so that `K_off * (2 * w^(-c))^2 < ε / 2` for all `w ≥ w₀`
  have hw_tendsto : Filter.Tendsto (fun w : ℕ => K_off * (2 * (w : ℝ) ^ (-c)) ^ 2)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun w : ℕ => (w : ℝ) ^ (-c)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hc_pos).comp tendsto_natCast_atTop_atTop
    have hsq := ((hpow.const_mul 2).pow 2).const_mul K_off
    simpa using hsq
  obtain ⟨w₁, hw₁⟩ := Filter.eventually_atTop.mp
    (hw_tendsto.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  refine ⟨max w₁ 4, le_max_right _ _, fun w hw => ?_⟩
  have hw4 : 4 ≤ w := le_trans (le_max_right _ _) hw
  have hw_small : K_off * (2 * (w : ℝ) ^ (-c)) ^ 2 < ε / 2 := hw₁ w (le_trans (le_max_left _ _) hw)
  -- `h(X) = ⌊X^η⌋₊ → ∞` as `X → ∞`
  have hh_atTop : Filter.Tendsto (fun X : ℝ => ⌊X ^ η⌋₊) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro n
    obtain ⟨X₀, hX₀⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hη0) (n : ℝ)
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  have hU2_ev := hh_atTop.eventually (hU2_bound w hw4)
  -- Eventually `(log h)^(-c) ≤ w^(-c)`
  have hlogh_ev : ∀ᶠ X : ℝ in Filter.atTop, (Real.log (⌊X ^ η⌋₊ : ℝ)) ^ (-c) ≤ (w : ℝ) ^ (-c) := by
    have hlog_atTop : Filter.Tendsto (fun X : ℝ => Real.log (⌊X ^ η⌋₊ : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hh_atTop)
    have h1 := (tendsto_rpow_neg_atTop hc_pos).comp hlog_atTop
    have hw_posR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    exact (h1.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hw_posR (-c)))).mono
      (fun _ hx => le_of_lt hx)
  -- Eventually `X^η ≤ X^θ` and `X^η ≤ X / 2` and `T_sieve ≤ X^θ`
  have hY_atTop : Filter.Tendsto (fun X : ℝ => X ^ θ) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hθ0
  have hT_ev := hY_atTop.eventually_ge_atTop (max T_sieve 4)
  have hXη_le_Y : ∀ᶠ X : ℝ in Filter.atTop, X ^ η ≤ X ^ θ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact Real.rpow_le_rpow_of_exponent_le hX (le_of_lt hηθ)
  have hXη_le_X : ∀ᶠ X : ℝ in Filter.atTop, X ^ η ≤ X := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    simpa using Real.rpow_le_rpow_of_exponent_le hX (le_trans (le_of_lt hηθ) hθ1)
  have hh_ge2 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ ⌊X ^ η⌋₊ :=
    hh_atTop.eventually_ge_atTop 2
  -- Diagonal error `(L^2 / (h^2 * Y)) * diag_bound → 0` as `X → ∞`
  let Wrat : ℝ := (primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)
  have hdiag_tendsto : Filter.Tendsto
      (fun X : ℝ =>
        ((Real.log X) ^ 2 / ((⌊X ^ η⌋₊ : ℝ) ^ 2 * X ^ θ)) *
          (2 * (⌊X ^ η⌋₊ : ℝ) * ((Real.log (⌊X ^ η⌋₊ : ℝ)) ^ 2 + Wrat ^ 2) *
            (X ^ θ + (⌊X ^ η⌋₊ : ℝ) + 2)))
      Filter.atTop (nhds 0) := by
    -- Bound by `C_d * (Real.log X)^4 / X^η → 0`
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < η / 4 by linarith)).tendsto_div_nhds_zero
    have hlog4 : Filter.Tendsto (fun X : ℝ => (Real.log X) ^ 4 / X ^ η) Filter.atTop (nhds 0) := by
      have hpow := hlo.pow 4
      simp only [zero_pow (by norm_num : 4 ≠ 0)] at hpow
      refine hpow.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      rw [div_pow, ← Real.rpow_natCast (X ^ (η / 4)) 4, ← Real.rpow_mul (le_of_lt hX)]
      congr 2; push_cast; ring
    let C_d : ℝ := 12 * (1 + Wrat ^ 2)
    have hCd_tendsto : Filter.Tendsto (fun X : ℝ => C_d * ((Real.log X) ^ 4 / X ^ η))
        Filter.atTop (nhds 0) := by simpa using hlog4.const_mul C_d
    refine squeeze_zero' ?_ ?_ hCd_tendsto
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp 1), hXη_le_Y, hXη_le_X, hT_ev, hh_ge2]
        with X hXe hηY hηX hT hh2
      have hX1 : 1 ≤ X := le_trans (by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1); linarith) hXe
      have hY_ge4 : 4 ≤ X ^ θ := le_trans (le_max_right _ _) hT
      have hY_pos : 0 < X ^ θ := by linarith
      have hh_pos : (0 : ℝ) < (⌊X ^ η⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊X ^ η⌋₊)
      have hh_le_Xη : (⌊X ^ η⌋₊ : ℝ) ≤ X ^ η := Nat.floor_le (by positivity)
      have hXη_le_2h : X ^ η ≤ 2 * (⌊X ^ η⌋₊ : ℝ) := by
        have hlt := Nat.lt_floor_add_one (X ^ η)
        have h1 : (1 : ℝ) ≤ (⌊X ^ η⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊X ^ η⌋₊)
        linarith
      have hlogX_ge1 : 1 ≤ Real.log X := by
        have := Real.log_le_log (Real.exp_pos 1) hXe
        simpa using this
      have hlogh_le : Real.log (⌊X ^ η⌋₊ : ℝ) ≤ Real.log X :=
        Real.log_le_log hh_pos (le_trans hh_le_Xη hηX)
      have hlogh_nn : 0 ≤ Real.log (⌊X ^ η⌋₊ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ⌊X ^ η⌋₊))
      have hlogh_sq : (Real.log (⌊X ^ η⌋₊ : ℝ)) ^ 2 + Wrat ^ 2 ≤ (1 + Wrat ^ 2) * (Real.log X) ^ 2 := by
        have hsq : (Real.log (⌊X ^ η⌋₊ : ℝ)) ^ 2 ≤ (Real.log X) ^ 2 := by nlinarith
        have h1sq : 1 ≤ (Real.log X) ^ 2 := by nlinarith
        nlinarith [sq_nonneg Wrat]
      have hYadd : X ^ θ + (⌊X ^ η⌋₊ : ℝ) + 2 ≤ 3 * X ^ θ := by linarith
      have hstep1 : ((Real.log X) ^ 2 / ((⌊X ^ η⌋₊ : ℝ) ^ 2 * X ^ θ)) *
          (2 * (⌊X ^ η⌋₊ : ℝ) * ((Real.log (⌊X ^ η⌋₊ : ℝ)) ^ 2 + Wrat ^ 2) *
            (X ^ θ + (⌊X ^ η⌋₊ : ℝ) + 2)) =
          (2 / (⌊X ^ η⌋₊ : ℝ)) * (Real.log X) ^ 2 *
            ((Real.log (⌊X ^ η⌋₊ : ℝ)) ^ 2 + Wrat ^ 2) *
            ((X ^ θ + (⌊X ^ η⌋₊ : ℝ) + 2) / X ^ θ) := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hY_pos]
      rw [hstep1]
      have hinv_h : 2 / (⌊X ^ η⌋₊ : ℝ) ≤ 4 / X ^ η := by
        rw [div_le_div_iff₀ hh_pos (Real.rpow_pos_of_pos (by linarith) η)]
        linarith
      have hYrat : (X ^ θ + (⌊X ^ η⌋₊ : ℝ) + 2) / X ^ θ ≤ 3 :=
        (div_le_iff₀ hY_pos).mpr (by linarith)
      have hprod1 : (2 / (⌊X ^ η⌋₊ : ℝ)) * (Real.log X) ^ 2 ≤ (4 / X ^ η) * (Real.log X) ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_h (sq_nonneg _)
      have hprod2 : (2 / (⌊X ^ η⌋₊ : ℝ)) * (Real.log X) ^ 2 *
            ((Real.log (⌊X ^ η⌋₊ : ℝ)) ^ 2 + Wrat ^ 2) ≤
          (4 / X ^ η) * (Real.log X) ^ 2 * ((1 + Wrat ^ 2) * (Real.log X) ^ 2) :=
        mul_le_mul hprod1 hlogh_sq (by positivity) (by positivity)
      have hprod3 : (2 / (⌊X ^ η⌋₊ : ℝ)) * (Real.log X) ^ 2 *
            ((Real.log (⌊X ^ η⌋₊ : ℝ)) ^ 2 + Wrat ^ 2) *
            ((X ^ θ + (⌊X ^ η⌋₊ : ℝ) + 2) / X ^ θ) ≤
          (4 / X ^ η) * (Real.log X) ^ 2 * ((1 + Wrat ^ 2) * (Real.log X) ^ 2) * 3 :=
        mul_le_mul hprod2 hYrat (by positivity) (by positivity)
      refine le_trans hprod3 (le_of_eq ?_)
      dsimp [C_d]; ring
  have hdiag_ev := hdiag_tendsto.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  -- Assemble for all sufficiently large `X`
  filter_upwards [hU2_ev, hlogh_ev, hT_ev, hXη_le_Y, hXη_le_X, hh_ge2, hdiag_ev,
    eventually_ge_atTop (2 : ℝ)]
    with X hU2X hloghX hTX hηY hηX hh2 hdiagX hX2
  set Y : ℝ := X ^ θ
  set h : ℕ := ⌊X ^ η⌋₊
  have hY_ge4 : 4 ≤ Y := le_trans (le_max_right _ _) hTX
  have hY_pos : 0 < Y := by linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hh_le_Xη : (h : ℝ) ≤ X ^ η := Nat.floor_le (by positivity)
  have hh_le_Y : (h : ℝ) ≤ Y := le_trans hh_le_Xη hηY
  have hh_le_X : (h : ℝ) ≤ X := le_trans hh_le_Xη hηX
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  -- Pull `(Real.log X / h)^2` out of `blockL2Sq`
  have hpull : blockL2Sq X Y (fun N =>
      (Real.log X / (h : ℝ)) * (logGoldbachCount h N - roughModelCount h w N)) =
      ((Real.log X) ^ 2 / ((h : ℝ) ^ 2 * Y)) *
        ∑ N ∈ evenBlock X Y, (logGoldbachCount h N - roughModelCount h w N) ^ 2 := by
    unfold blockL2Sq
    simp_rw [mul_pow, ← Finset.mul_sum]
    field_simp [ne_of_gt hh_pos, ne_of_gt hY_pos]
  rw [hpull]
  -- Apply `sum_evenBlock_convErr_sq_le` and split `d = 0` from `d ≠ 0`
  have hconv := sum_evenBlock_convErr_sq_le (X := X) (Y := Y) (h := h) (w := w) hh_le_X (le_of_lt hY_pos)
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(h : ℤ)) (h : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h0mem] at hconv
  -- Bound off-diagonal sum via Cauchy–Schwarz
  let S_off := (Finset.Icc (-(h : ℤ)) (h : ℤ)).erase 0
  have hCS_sq : (∑ d ∈ S_off, autocorr (smallSummandError h w) h d * enlargedPairCount X Y h d) ^ 2 ≤
      (∑ d ∈ S_off, (autocorr (smallSummandError h w) h d) ^ 2) *
      (∑ d ∈ S_off, (enlargedPairCount X Y h d) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S_off
      (fun d => autocorr (smallSummandError h w) h d) (fun d => enlargedPairCount X Y h d)
  have hauto_sub : ∑ d ∈ S_off, (autocorr (smallSummandError h w) h d) ^ 2 ≤
      ∑ d ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (autocorr (smallSummandError h w) h d) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
  have hauto_U2 : ∑ d ∈ S_off, (autocorr (smallSummandError h w) h d) ^ 2 ≤
      C₀ * (h : ℝ) ^ 3 * (2 * (w : ℝ) ^ (-c)) ^ 4 := by
    refine le_trans hauto_sub (le_trans hU2X ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity) (by linarith) 4
  -- Bound `∑ d ∈ S_off, (enlargedPairCount X Y h d)^2` using `hSieve` and `sum_singularFactor_sq_Icc_le`
  have hpair_sq : ∑ d ∈ S_off, (enlargedPairCount X Y h d) ^ 2 ≤
      ((32784 / θ ^ 2) * Y / (Real.log X) ^ 2) ^ 2 * (2 * (Real.exp 18 + 2400) * (h : ℝ)) := by
    have hterm_le : ∀ d ∈ S_off,
        (enlargedPairCount X Y h d) ^ 2 ≤
        ((32784 / θ ^ 2) * Y / (Real.log X) ^ 2) ^ 2 * (singularFactor d.natAbs) ^ 2 := by
      intro d hd
      have hd_ne : d ≠ 0 := (Finset.mem_erase.mp hd).1
      have h1 := enlargedPairCount_le_coveredBySingleShift X Y h d
      have h2 := hSieve (X - (h : ℝ)) (Y + (h : ℝ)) (by linarith)
        (le_trans (le_max_left _ _) (by linarith)) d hd_ne
      rw [sieve_singularFactor_eq] at h2
      have hYh_le : Y + (h : ℝ) ≤ 2 * Y := by linarith
      have hlogY_le : θ * Real.log X ≤ Real.log (Y + (h : ℝ)) := by
        have hEq : Real.log Y = θ * Real.log X := Real.log_rpow (by linarith) θ
        rw [← hEq]
        exact Real.log_le_log hY_pos (by linarith)
      have hlogY_pos : 0 < θ * Real.log X := mul_pos hθ0 hlogX_pos
      have hlog_sq : (θ * Real.log X) ^ 2 ≤ (Real.log (Y + (h : ℝ))) ^ 2 := by nlinarith
      have hfrac : (Y + (h : ℝ)) / (Real.log (Y + (h : ℝ))) ^ 2 ≤
          (2 * Y) / (θ * Real.log X) ^ 2 := by
        calc (Y + (h : ℝ)) / (Real.log (Y + (h : ℝ))) ^ 2
            ≤ (2 * Y) / (Real.log (Y + (h : ℝ))) ^ 2 :=
              div_le_div_of_nonneg_right hYh_le (sq_nonneg _)
          _ ≤ (2 * Y) / (θ * Real.log X) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogY_pos) hlog_sq
      have hcomb : enlargedPairCount X Y h d ≤
          ((32784 / θ ^ 2) * Y / (Real.log X) ^ 2) * singularFactor d.natAbs := by
        have hsf_nn : 0 ≤ singularFactor d.natAbs := le_trans (by norm_num) (one_le_singularFactor _)
        have hstep := le_trans h1 h2
        have hmul : 16392 * singularFactor d.natAbs * (Y + (h : ℝ)) / (Real.log (Y + (h : ℝ))) ^ 2 ≤
            16392 * singularFactor d.natAbs * ((2 * Y) / (θ * Real.log X) ^ 2) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hfrac (by positivity)
        refine le_trans hstep (le_trans hmul (le_of_eq ?_))
        field_simp [ne_of_gt hθ0, ne_of_gt hlogX_pos]; ring
      have hsq := pow_le_pow_left₀ (enlargedPairCount_nonneg X Y h d) hcomb 2
      simpa [mul_pow] using hsq
    calc ∑ d ∈ S_off, (enlargedPairCount X Y h d) ^ 2
        ≤ ∑ d ∈ S_off, ((32784 / θ ^ 2) * Y / (Real.log X) ^ 2) ^ 2 * (singularFactor d.natAbs) ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = ((32784 / θ ^ 2) * Y / (Real.log X) ^ 2) ^ 2 * ∑ d ∈ S_off, (singularFactor d.natAbs) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((32784 / θ ^ 2) * Y / (Real.log X) ^ 2) ^ 2 * (2 * (Real.exp 18 + 2400) * (h : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          -- Split `S_off` into positive and negative shifts, each summing to `∑_{k=1}^h singularFactor k ^ 2`
          have hSoff_eq : ∑ d ∈ S_off, (singularFactor d.natAbs) ^ 2 =
              2 * ∑ k ∈ Finset.Icc 1 h, (singularFactor k) ^ 2 := by
            have hpart : S_off = (Finset.Icc 1 h).image (fun k : ℕ => (k : ℤ)) ∪
                (Finset.Icc 1 h).image (fun k : ℕ => -(k : ℤ)) := by
              ext d
              simp only [S_off, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
              constructor
              · rintro ⟨hne, hlo, hhi⟩
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact Or.inr ⟨d.natAbs, ⟨by omega, by omega⟩, by omega⟩
                · exact Or.inl ⟨d.natAbs, ⟨by omega, by omega⟩, by omega⟩
              · rintro (⟨k, ⟨hk1, hkh⟩, rfl⟩ | ⟨k, ⟨hk1, hkh⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
            have hdisj : Disjoint ((Finset.Icc 1 h).image (fun k : ℕ => (k : ℤ)))
                ((Finset.Icc 1 h).image (fun k : ℕ => -(k : ℤ))) := by
              rw [Finset.disjoint_left]
              intro d hd1 hd2
              rcases Finset.mem_image.mp hd1 with ⟨k1, hk1, rfl⟩
              rcases Finset.mem_image.mp hd2 with ⟨k2, hk2, heq⟩
              have := (Finset.mem_Icc.mp hk1).1
              have := (Finset.mem_Icc.mp hk2).1
              omega
            rw [hpart, Finset.sum_union hdisj,
              Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab),
              Finset.sum_image (fun a _ b _ hab => by omega)]
            simp only [Int.natAbs_natCast, Int.natAbs_neg]
            ring
          rw [hSoff_eq]
          have := sum_singularFactor_sq_Icc_le (h := h) (by omega)
          linarith
  -- Take square roots of Cauchy–Schwarz
  have hoff_le : ∑ d ∈ S_off, autocorr (smallSummandError h w) h d * enlargedPairCount X Y h d ≤
      K_off * (2 * (w : ℝ) ^ (-c)) ^ 2 * ((h : ℝ) ^ 2 * Y / (Real.log X) ^ 2) := by
    have hprod_le : (∑ d ∈ S_off, autocorr (smallSummandError h w) h d * enlargedPairCount X Y h d) ^ 2 ≤
        (K_off * (2 * (w : ℝ) ^ (-c)) ^ 2 * ((h : ℝ) ^ 2 * Y / (Real.log X) ^ 2)) ^ 2 := by
      refine le_trans hCS_sq (le_trans (mul_le_mul hauto_U2 hpair_sq
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (le_of_eq ?_))
      dsimp [K_off]
      have hsqC₀ : (Real.sqrt C₀) ^ 2 = C₀ := Real.sq_sqrt (le_of_lt hC₀_pos)
      have hsqE : (Real.sqrt (2 * (Real.exp 18 + 2400))) ^ 2 = 2 * (Real.exp 18 + 2400) :=
        Real.sq_sqrt (by positivity)
      calc C₀ * (h : ℝ) ^ 3 * (2 * (w : ℝ) ^ (-c)) ^ 4 *
            (((32784 / θ ^ 2) * Y / (Real.log X) ^ 2) ^ 2 * (2 * (Real.exp 18 + 2400) * (h : ℝ)))
          = (Real.sqrt C₀) ^ 2 * (Real.sqrt (2 * (Real.exp 18 + 2400))) ^ 2 *
            (32784 / θ ^ 2) ^ 2 * (2 * (w : ℝ) ^ (-c)) ^ 4 *
            ((h : ℝ) ^ 2 * Y / (Real.log X) ^ 2) ^ 2 := by
              rw [hsqC₀, hsqE]; ring
        _ = (Real.sqrt C₀ * Real.sqrt (2 * (Real.exp 18 + 2400)) * (32784 / θ ^ 2) *
            (2 * (w : ℝ) ^ (-c)) ^ 2 * ((h : ℝ) ^ 2 * Y / (Real.log X) ^ 2)) ^ 2 := by ring
    exact le_of_sq_le_sq hprod_le (by positivity)
  -- Combine diagonal (`< ε / 2`) and off-diagonal (`< ε / 2`)
  have hdiag_le := diag_term_le (X := X) (Y := Y) (h := h) (w := w) hh_le_X (le_of_lt hY_pos)
  have hscale_nn : 0 ≤ (Real.log X) ^ 2 / ((h : ℝ) ^ 2 * Y) := by positivity
  have htot : ((Real.log X) ^ 2 / ((h : ℝ) ^ 2 * Y)) *
      ∑ N ∈ evenBlock X Y, (logGoldbachCount h N - roughModelCount h w N) ^ 2 ≤
      ((Real.log X) ^ 2 / ((h : ℝ) ^ 2 * Y)) *
        (2 * (h : ℝ) * ((Real.log (h : ℝ)) ^ 2 + Wrat ^ 2) * (Y + (h : ℝ) + 2)) +
      K_off * (2 * (w : ℝ) ^ (-c)) ^ 2 := by
    have hsum_le : ∑ N ∈ evenBlock X Y, (logGoldbachCount h N - roughModelCount h w N) ^ 2 ≤
        2 * (h : ℝ) * ((Real.log (h : ℝ)) ^ 2 + Wrat ^ 2) * (Y + (h : ℝ) + 2) +
        K_off * (2 * (w : ℝ) ^ (-c)) ^ 2 * ((h : ℝ) ^ 2 * Y / (Real.log X) ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le hscale_nn
    refine le_trans hmul (le_of_eq ?_)
    rw [mul_add]
    congr 1
    field_simp [ne_of_gt hh_pos, ne_of_gt hY_pos, ne_of_gt hlogX_pos]
  linarith

end Goldbach

