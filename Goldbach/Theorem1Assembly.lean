module
public import Goldbach.AppendixBSieve
public import PrimeNumberTheoremAnd.Consequences
public import Mathlib.Tactic
@[expose] public section

/-!
# Assembly of Theorem 1 & Representation-Count Corollary (G1-T5, Release-1 Root 1)

Combines:
- `BackwardWindowMeanSquare θ η` (Step A: `(log X / h) * roughModelCount h w → primorialApprox w`);
- `Goldbach.AppendixBSieve` (Step B: `(log X / h) * (logGoldbachCount h - roughModelCount h w) → 0`);
- `Goldbach.SingularSeries` (Step B: `primorialApprox w - singularSeries → 0` and `blockL2Sq 𝔖 → goldbachConst`);
- `PrimeNumberTheoremAnd.Consequences` `pi_alt'` (Step C: `log h / h ~ 1 / K_h`);
to prove all three conclusions of `goldbachSmallSummand_asymptotic_of_windowAndU2`.
-/

namespace Goldbach

open Filter Finset Asymptotics

/-! ## Step A: `BackwardWindowMeanSquare` discharges `(log X / h) * B_w - F_W` -/

/-- Exact decomposition of `roughModelCount h w N` by reduced residue classes modulo `W = primorial w`,
valid whenever `h + w < N`. -/
theorem roughModelCount_eq_residue_sum {h w N : ℕ} (hN : h + w < N) :
    roughModelCount h w N =
      ((primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)) *
        ∑ a ∈ (Finset.range (primorial w)).filter
          (fun a => Nat.Coprime a (primorial w) ∧ Nat.Coprime (N + primorial w - a) (primorial w)),
          (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % primorial w = a % primorial w)).card : ℝ) := by
  let W := primorial w
  have hW : 0 < W := primorial_pos w
  unfold roughModelCount
  have h1 : ∀ j ∈ Finset.Icc 1 h,
      (if Nat.Coprime j W then (W : ℝ) / (Nat.totient W : ℝ) else 0) *
      (if j ≤ N ∧ Nat.Prime (N - j) then 1 else 0) =
      if Nat.Coprime j W ∧ Nat.Prime (N - j) then (W : ℝ) / (Nat.totient W : ℝ) else 0 := by
    intro j hj
    have hjh : j ≤ h := (Finset.mem_Icc.mp hj).2
    have hjN : j ≤ N := by omega
    by_cases hc : Nat.Coprime j W <;> by_cases hp : Nat.Prime (N - j) <;> simp [hc, hp, hjN]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  -- Biject `{j ∈ Icc 1 h | Coprime j W ∧ Prime (N - j)}` with `{q ∈ Ico (N - h) N | Prime q ∧ Coprime (N - q) W}`
  -- then partition by `q % W`
  have hcard_eq : ((Finset.Icc 1 h).filter (fun j => Nat.Coprime j W ∧ Nat.Prime (N - j))).card =
      ((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ Nat.Coprime (N - q) W)).card := by
    refine Finset.card_bij (fun j _ => N - j) ?_ ?_ ?_
    · intro j hj
      have ⟨hIcc, hcop, hp⟩ := Finset.mem_filter.mp hj
      have ⟨hj1, hjh⟩ := Finset.mem_Icc.mp hIcc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp, ?_⟩
      have hsub : N - (N - j) = j := by omega
      rwa [hsub]
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).2
      omega
    · intro q hq
      have ⟨hIco, hp, hcop⟩ := Finset.mem_filter.mp hq
      have ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hIco
      refine ⟨N - q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop, ?_⟩, by omega⟩
      have hsub : N - (N - q) = q := by omega
      rwa [hsub]
  rw [hcard_eq]
  -- Partition `S_q = {q ∈ Ico (N - h) N | q.Prime ∧ Coprime (N - q) W}` by `a = q % W`
  let S_a := (Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (N + W - a) W)
  have hpart : (Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ Nat.Coprime (N - q) W) =
      S_a.biUnion (fun a => (Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_biUnion, S_a, Finset.mem_range]
    constructor
    · rintro ⟨hIco, hqP, hcopNq⟩
      have ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hIco
      have hqw : w < q := by omega
      -- Since `q` is prime and `q > w`, `q` is coprime to `W = primorial w`
      have hcopqW : Nat.Coprime q W := by
        rw [hqP.coprime_iff_not_dvd]
        intro hdvd
        have hlt := (prime_dvd_primorial_iff hqP).mp hdvd
        omega
      have hcop_mod : Nat.Coprime (q % W) W := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod]
        rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcopqW
      have hmod_Nq : (N + W - q % W) % W = (N - q) % W := by
        have hq_eq : q = W * (q / W) + q % W := (Nat.div_add_mod q W).symm
        have hge1 : q % W ≤ N + W := le_trans (le_of_lt (Nat.mod_lt q hW)) (Nat.le_add_left _ _)
        have hge2 : q ≤ N := by omega
        have hcong : ((N + W - q % W : ℕ) : ℤ) ≡ ((N - q : ℕ) : ℤ) [ZMOD (W : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨-((q / W : ℕ) : ℤ) - 1, ?_⟩
          rw [Nat.cast_sub hge1, Nat.cast_sub hge2]
          have hqZ : (q : ℤ) = (W : ℤ) * ((q / W : ℕ) : ℤ) + ((q % W : ℕ) : ℤ) := by exact_mod_cast hq_eq
          push_cast; linarith
        exact_mod_cast hcong
      have hcop_Nmod : Nat.Coprime (N + W - q % W) W := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod_Nq]
        rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcopNq
      exact ⟨q % W, ⟨Nat.mod_lt q hW, hcop_mod, hcop_Nmod⟩, hIco, hqP, (Nat.mod_mod q W).symm⟩
    · rintro ⟨a, ⟨ha_lt, _, hcopNa⟩, hIco, hqP, hmod⟩
      have hq2 := (Finset.mem_Ico.mp hIco).2
      rw [Nat.mod_eq_of_lt ha_lt] at hmod
      have hmod_Nq : (N - q) % W = (N + W - a) % W := by
        have hq_eq : q = W * (q / W) + a := by rw [← hmod]; exact (Nat.div_add_mod q W).symm
        have hge1 : a ≤ N + W := le_trans (le_of_lt ha_lt) (Nat.le_add_left _ _)
        have hge2 : q ≤ N := by omega
        have hcong : ((N - q : ℕ) : ℤ) ≡ ((N + W - a : ℕ) : ℤ) [ZMOD (W : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨((q / W : ℕ) : ℤ) + 1, ?_⟩
          rw [Nat.cast_sub hge1, Nat.cast_sub hge2]
          have hqZ : (q : ℤ) = (W : ℤ) * ((q / W : ℕ) : ℤ) + (a : ℤ) := by exact_mod_cast hq_eq
          push_cast; linarith
        exact_mod_cast hcong
      refine ⟨hIco, hqP, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod_Nq]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcopNa
  rw [hpart, Finset.card_biUnion]
  · push_cast; rfl
  · intro a₁ ha₁ a₂ ha₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_filter]
    intro q _ ⟨_, hm1⟩ ⟨_, hm2⟩
    have hlt1 := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have hlt2 := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
    rw [Nat.mod_eq_of_lt hlt1] at hm1
    rw [Nat.mod_eq_of_lt hlt2] at hm2
    exact hne (hm1.symm.trans hm2)

/-- Under `BackwardWindowMeanSquare θ η`, for every fixed `w ≥ 3`,
`blockL2Sq X (X^θ) (fun N => (log X / h) * roughModelCount h w N - primorialApprox w N) → 0`. -/
theorem tendsto_blockL2Sq_roughModel_sub_primorialApprox
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηθ : η < θ)
    (hWin : BackwardWindowMeanSquare θ η) {w : ℕ} (hw : 3 ≤ w) :
    Filter.Tendsto
      (fun X : ℝ =>
        blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / (⌊X ^ η⌋₊ : ℝ)) * roughModelCount ⌊X ^ η⌋₊ w N - primorialApprox w N))
      Filter.atTop (nhds 0) := by
  let W := primorial w
  have hW_pos : 0 < W := primorial_pos w
  have hW_ge1 : 1 ≤ W := hW_pos
  let redSet := (Finset.range W).filter (fun a => Nat.Coprime a W)
  let C_W : ℝ := ((W : ℝ) / (Nat.totient W : ℝ)) ^ 2 * (W : ℝ)
  have hCW_nn : 0 ≤ C_W := by dsimp [C_W]; positivity
  -- Each reduced residue `a ∈ redSet` has mean-square error `→ 0` by `hWin`
  have hsum_tendsto : Filter.Tendsto
      (fun X : ℝ => C_W * ∑ a ∈ redSet,
        (1 / X ^ θ) * ∑ n ∈ intBlock X (X ^ θ),
          ((Real.log X / (⌊X ^ η⌋₊ : ℝ)) *
            (((Finset.Ico (n - ⌊X ^ η⌋₊) n).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
           1 / (Nat.totient W : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun X : ℝ => ∑ a ∈ redSet,
        (1 / X ^ θ) * ∑ n ∈ intBlock X (X ^ θ),
          ((Real.log X / (⌊X ^ η⌋₊ : ℝ)) *
            (((Finset.Ico (n - ⌊X ^ η⌋₊) n).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
           1 / (Nat.totient W : ℝ)) ^ 2)
        Filter.atTop (nhds (∑ _a ∈ redSet, (0 : ℝ))) :=
      tendsto_finsetSum redSet fun a ha => hWin W a hW_ge1 (Finset.mem_filter.mp ha).2
    simpa using h0.const_mul C_W
  refine squeeze_zero' ?_ ?_ hsum_tendsto
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    unfold blockL2Sq
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · -- For `X` large enough that `X ^ η + w + 1 < X`, `N > h + w` for all `N ∈ evenBlock X (X^θ)`
    have hX_big : ∀ᶠ X : ℝ in Filter.atTop, (⌊X ^ η⌋₊ : ℝ) + (w : ℝ) + 1 < X := by
      -- Since `η < θ ≤ 1`, `X^η / X = X^(η - 1) → 0`
      have hsub : Filter.Tendsto (fun X : ℝ => X ^ (η - 1)) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < -(η - 1)) |>.congr (fun X => by ring_nf)
      have hhalf := hsub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hhalf, eventually_ge_atTop (2 * ((w : ℝ) + 2))] with X hXr hXw
      have hX_pos : 0 < X := by linarith
      have hXη_le : X ^ η ≤ (1 / 2) * X := by
        have hmul : X ^ η = X ^ (η - 1) * X := by
          rw [← Real.rpow_add_one (ne_of_gt hX_pos)]; congr 1; ring
        rw [hmul]
        nlinarith
      have hfl : (⌊X ^ η⌋₊ : ℝ) ≤ X ^ η := Nat.floor_le (by positivity)
      linarith
    filter_upwards [hX_big, eventually_ge_atTop (1 : ℝ)] with X hXbig hX1
    set Y : ℝ := X ^ θ
    set h : ℕ := ⌊X ^ η⌋₊
    have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by linarith) θ
    unfold blockL2Sq
    have hpull : C_W * ∑ a ∈ redSet,
        (1 / Y) * ∑ n ∈ intBlock X Y,
          ((Real.log X / (h : ℝ)) *
            (((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
           1 / (Nat.totient W : ℝ)) ^ 2 =
        (1 / Y) * ∑ n ∈ intBlock X Y,
          C_W * ∑ a ∈ redSet,
            ((Real.log X / (h : ℝ)) *
              (((Finset.Ico (n - h) n).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
             1 / (Nat.totient W : ℝ)) ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _
      apply Finset.sum_congr rfl; intro a _
      ring
    rw [hpull]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ N ∈ evenBlock X Y,
          ((Real.log X / (h : ℝ)) * roughModelCount h w N - primorialApprox w N) ^ 2
        ≤ ∑ N ∈ evenBlock X Y,
            C_W * ∑ a ∈ redSet,
              ((Real.log X / (h : ℝ)) *
                (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
               1 / (Nat.totient W : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro N hN
          have hNIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1
          have hNgt : h + w < N := by
            have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
            have h2 : (h : ℝ) + (w : ℝ) < (⌊X⌋₊ : ℝ) := by linarith
            have h3 : h + w < ⌊X⌋₊ := by exact_mod_cast h2
            omega
          let S_N := (Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (N + W - a) W)
          have hSN_sub : S_N ⊆ redSet := by
            intro a ha; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩
          have hSN_card : (S_N.card : ℝ) ≤ (W : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          have hdiff : (Real.log X / (h : ℝ)) * roughModelCount h w N - primorialApprox w N =
              ((W : ℝ) / (Nat.totient W : ℝ)) *
                ∑ a ∈ S_N,
                  ((Real.log X / (h : ℝ)) *
                    (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
                   1 / (Nat.totient W : ℝ)) := by
            rw [roughModelCount_eq_residue_sum hNgt]
            unfold primorialApprox
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            dsimp [W, S_N]; ring
          rw [hdiff, mul_pow]
          have hCS : (∑ a ∈ S_N,
              ((Real.log X / (h : ℝ)) *
                (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
               1 / (Nat.totient W : ℝ))) ^ 2 ≤
              (S_N.card : ℝ) * ∑ a ∈ S_N,
              ((Real.log X / (h : ℝ)) *
                (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
               1 / (Nat.totient W : ℝ)) ^ 2 := by
            have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_N (fun _ => (1 : ℝ))
              (fun a => (Real.log X / (h : ℝ)) *
                (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
                1 / (Nat.totient W : ℝ))
            simpa using h1
          have hsum_mono : ∑ a ∈ S_N,
              ((Real.log X / (h : ℝ)) *
                (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
               1 / (Nat.totient W : ℝ)) ^ 2 ≤
              ∑ a ∈ redSet,
              ((Real.log X / (h : ℝ)) *
                (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
               1 / (Nat.totient W : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hSN_sub fun _ _ _ => sq_nonneg _
          have hCS2 : (∑ a ∈ S_N,
              ((Real.log X / (h : ℝ)) *
                (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
               1 / (Nat.totient W : ℝ))) ^ 2 ≤
              (W : ℝ) * ∑ a ∈ redSet,
              ((Real.log X / (h : ℝ)) *
                (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
               1 / (Nat.totient W : ℝ)) ^ 2 := by
            refine le_trans hCS ?_
            exact mul_le_mul hSN_card hsum_mono (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg W)
          dsimp [C_W]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hCS2 (sq_nonneg _)
      _ ≤ ∑ N ∈ intBlock X Y,
            C_W * ∑ a ∈ redSet,
              ((Real.log X / (h : ℝ)) *
                (((Finset.Ico (N - h) N).filter (fun q => q.Prime ∧ q % W = a % W)).card : ℝ) -
               1 / (Nat.totient W : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg hCW_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ## Step B: Combined `L²` convergence for `(log X / h) * logGoldbachCount h - singularSeries` -/

theorem tendsto_blockL2Sq_logGoldbach_sub_singularSeries
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηθ : η < θ)
    (hWin : BackwardWindowMeanSquare θ η)
    (hU2 : ShortGowersU2Uniformity) :
    Filter.Tendsto
      (fun X : ℝ =>
        blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / (⌊X ^ η⌋₊ : ℝ)) * logGoldbachCount ⌊X ^ η⌋₊ N - singularSeries N))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w₁, hw₁4, hw₁⟩ := blockL2Sq_logGoldbach_sub_roughModel_small hθ0 hθ1 hη0 hηθ hU2
    (show (0 : ℝ) < ε / 9 by linarith)
  obtain ⟨w₂, hw₂3, hw₂⟩ := blockL2Sq_primorialApprox_sub_singularSeries_small hθ0 hθ1
    (show (0 : ℝ) < ε / 9 by linarith)
  let w := max w₁ w₂
  have hw3 : 3 ≤ w := le_trans hw₂3 (le_max_right _ _)
  have hB_ev := hw₁ w (le_max_left _ _)
  have hT_ev := hw₂ w (le_max_right _ _)
  have hA_ev := (tendsto_blockL2Sq_roughModel_sub_primorialApprox hθ0 hθ1 hη0 hηθ hWin hw3).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 9 by linarith))
  have hcomb : ∀ᶠ X : ℝ in Filter.atTop,
      dist (blockL2Sq X (X ^ θ) (fun N =>
        (Real.log X / (⌊X ^ η⌋₊ : ℝ)) * logGoldbachCount ⌊X ^ η⌋₊ N - singularSeries N)) 0 < ε := by
    filter_upwards [hB_ev, hT_ev, hA_ev, eventually_ge_atTop (1 : ℝ)] with X hBX hTX hAX hX1
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    have hnn : 0 ≤ blockL2Sq X (X ^ θ) (fun N =>
        (Real.log X / (⌊X ^ η⌋₊ : ℝ)) * logGoldbachCount ⌊X ^ η⌋₊ N - singularSeries N) := by
      unfold blockL2Sq; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    -- Use `(a + b + c)^2 ≤ 3 a^2 + 3 b^2 + 3 c^2`
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have htri : blockL2Sq X (X ^ θ) (fun N =>
        (Real.log X / (⌊X ^ η⌋₊ : ℝ)) * logGoldbachCount ⌊X ^ η⌋₊ N - singularSeries N) ≤
        3 * blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / (⌊X ^ η⌋₊ : ℝ)) *
            (logGoldbachCount ⌊X ^ η⌋₊ N - roughModelCount ⌊X ^ η⌋₊ w N)) +
        3 * blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / (⌊X ^ η⌋₊ : ℝ)) * roughModelCount ⌊X ^ η⌋₊ w N - primorialApprox w N) +
        3 * blockL2Sq X (X ^ θ) (fun N => primorialApprox w N - singularSeries N) := by
      unfold blockL2Sq
      have hsum_le : ∑ N ∈ evenBlock X (X ^ θ),
          ((Real.log X / (⌊X ^ η⌋₊ : ℝ)) * logGoldbachCount ⌊X ^ η⌋₊ N - singularSeries N) ^ 2 ≤
          3 * ∑ N ∈ evenBlock X (X ^ θ),
            ((Real.log X / (⌊X ^ η⌋₊ : ℝ)) *
              (logGoldbachCount ⌊X ^ η⌋₊ N - roughModelCount ⌊X ^ η⌋₊ w N)) ^ 2 +
          3 * ∑ N ∈ evenBlock X (X ^ θ),
            ((Real.log X / (⌊X ^ η⌋₊ : ℝ)) * roughModelCount ⌊X ^ η⌋₊ w N - primorialApprox w N) ^ 2 +
          3 * ∑ N ∈ evenBlock X (X ^ θ), (primorialApprox w N - singularSeries N) ^ 2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro N _
        have hsplit : (Real.log X / (⌊X ^ η⌋₊ : ℝ)) * logGoldbachCount ⌊X ^ η⌋₊ N - singularSeries N =
            (Real.log X / (⌊X ^ η⌋₊ : ℝ)) *
              (logGoldbachCount ⌊X ^ η⌋₊ N - roughModelCount ⌊X ^ η⌋₊ w N) +
            ((Real.log X / (⌊X ^ η⌋₊ : ℝ)) * roughModelCount ⌊X ^ η⌋₊ w N - primorialApprox w N) +
            (primorialApprox w N - singularSeries N) := by ring
        rw [hsplit]
        exact hsq3 _ _ _
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / X ^ θ)
      linarith
    linarith
  exact Filter.eventually_atTop.mp hcomb

/-! ## Step C: PNT ratio `oddPrimesUpTo h` and Conclusion 3 -/

/-- Prime Number Theorem for odd primes up to `h`:
`((oddPrimesUpTo h).card : ℝ) / ((h : ℝ) / Real.log h) → 1` as `h → ∞`. -/
theorem tendsto_oddPrimesUpTo_card_div_pnt :
    Filter.Tendsto (fun h : ℕ => ((oddPrimesUpTo h).card : ℝ) / ((h : ℝ) / Real.log (h : ℝ)))
      Filter.atTop (nhds 1) := by
  have hpnt_real : Filter.Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      Filter.atTop (nhds 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp pi_alt'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (Real.log_pos hx))
  have hpnt_nat : Filter.Tendsto (fun h : ℕ => (Nat.primeCounting h : ℝ) / ((h : ℝ) / Real.log (h : ℝ)))
      Filter.atTop (nhds 1) := by
    have hcomp := hpnt_real.comp tendsto_natCast_atTop_atTop
    refine hcomp.congr fun h => ?_
    simp [Nat.floor_natCast]
  have hinv_tendsto : Filter.Tendsto (fun h : ℕ => (1 : ℝ) / ((h : ℝ) / Real.log (h : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have hnat := hlo.comp tendsto_natCast_atTop_atTop
    refine hnat.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    simp only [Function.comp_apply, Real.rpow_one, one_div_div]
  have hsub := hpnt_nat.sub hinv_tendsto
  simp only [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with h hh
  have hcard : (oddPrimesUpTo h).card + 1 = Nat.primeCounting h := by
    have h2mem : 2 ∈ (Finset.Icc 1 h).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
    have herase : ((Finset.Icc 1 h).filter Nat.Prime).erase 2 = oddPrimesUpTo h := by
      unfold oddPrimesUpTo
      ext p
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hne, ⟨h1, h2⟩, hp⟩; exact ⟨⟨by have := hp.two_le; omega, h2⟩, hp⟩
      · rintro ⟨⟨h3, h2⟩, hp⟩; exact ⟨by omega, ⟨by omega, h2⟩, hp⟩
    have hpc : ((Finset.Icc 1 h).filter Nat.Prime).card = Nat.primeCounting h := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
    rw [← herase, Finset.card_erase_add_one h2mem, hpc]
  have hcardR : ((oddPrimesUpTo h).card : ℝ) = (Nat.primeCounting h : ℝ) - 1 := by
    have : ((oddPrimesUpTo h).card : ℝ) + 1 = (Nat.primeCounting h : ℝ) := by exact_mod_cast hcard
    linarith
  rw [hcardR, sub_div]

/-- **Conclusion 3 of Release-1 Root 1:**
`blockL2Sq X (X^θ) (fun n => (log X / K_h) * G(n; h) - 𝔖(n)) → 0`. -/
theorem tendsto_blockL2Sq_normalized_goldbach_sub_singularSeries
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηθ : η < θ)
    (hWin : BackwardWindowMeanSquare θ η)
    (hU2 : ShortGowersU2Uniformity) :
    Filter.Tendsto
      (fun X : ℝ =>
        blockL2Sq X (X ^ θ) fun n =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
            (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n)
      Filter.atTop (nhds 0) := by
  have hh_atTop : Filter.Tendsto (fun X : ℝ => ⌊X ^ η⌋₊) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro n
    obtain ⟨X₀, hX₀⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hη0) (n : ℝ)
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  -- `r(X) := (h / log h) / K_h → 1`
  let r : ℝ → ℝ := fun X =>
    ((⌊X ^ η⌋₊ : ℝ) / Real.log (⌊X ^ η⌋₊ : ℝ)) / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 1) := by
    have h1 := (tendsto_oddPrimesUpTo_card_div_pnt.comp hh_atTop).inv₀ (by norm_num)
    simp only [inv_one] at h1
    refine h1.congr fun X => by dsimp [r]; rw [inv_div]
  have hlogG := tendsto_blockL2Sq_logGoldbach_sub_singularSeries hθ0 hθ1 hη0 hηθ hWin hU2
  -- Upper bound `blockL2Sq X (X^θ) singularSeries ≤ 4 * Real.exp 18 + 1` eventually
  have hS_bdd : ∀ᶠ X : ℝ in Filter.atTop,
      blockL2Sq X (X ^ θ) singularSeries ≤ 4 * Real.exp 18 + 1 := by
    have hlog4 := (tendsto_log_pow4_div_rpow hθ0 hθ1).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 18 by norm_num))
    filter_upwards [hlog4, eventually_ge_atTop (1 : ℝ)] with X hlogX hX1
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    unfold blockL2Sq
    have hsum_le : ∑ N ∈ evenBlock X (X ^ θ), (singularSeries N) ^ 2 ≤
        4 * ∑ N ∈ intBlock X (X ^ θ), (singularFactor N) ^ 2 := by
      calc ∑ N ∈ evenBlock X (X ^ θ), (singularSeries N) ^ 2
          ≤ ∑ N ∈ evenBlock X (X ^ θ), 4 * (singularFactor N) ^ 2 := by
            apply Finset.sum_le_sum
            intro N _
            rw [singularSeries_eq_two_twinPrimeConst_mul]
            have hc2 : twinPrimeConst ^ 2 ≤ 1 := by
              have := le_of_lt twinPrimeConst_pos; have := twinPrimeConst_le_one; nlinarith
            have hnn : 0 ≤ (singularFactor N) ^ 2 := sq_nonneg _
            nlinarith
        _ = 4 * ∑ N ∈ evenBlock X (X ^ θ), (singularFactor N) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ 4 * ∑ N ∈ intBlock X (X ^ θ), (singularFactor N) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
              (by norm_num)
    have hb := sum_singularFactor_sq_intBlock_le (X := X) (Y := X ^ θ) hX1 (le_of_lt hY_pos)
    have hstep : (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ), (singularSeries N) ^ 2 ≤
        4 * Real.exp 18 + 18 * ((1 + Real.log (X + X ^ θ)) ^ 4 / X ^ θ) := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_le (mul_le_mul_of_nonneg_left hb (by norm_num)))
        (le_of_lt (one_div_pos.mpr hY_pos))
      refine le_trans hmul (le_of_eq ?_)
      field_simp [ne_of_gt hY_pos]; ring
    linarith
  have hupper_tendsto : Filter.Tendsto
      (fun X : ℝ =>
        2 * (r X) ^ 2 * blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / (⌊X ^ η⌋₊ : ℝ)) * logGoldbachCount ⌊X ^ η⌋₊ N - singularSeries N) +
        2 * (r X - 1) ^ 2 * (4 * Real.exp 18 + 1))
      Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun X : ℝ => 2 * (r X) ^ 2 *
        blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / (⌊X ^ η⌋₊ : ℝ)) * logGoldbachCount ⌊X ^ η⌋₊ N - singularSeries N))
        Filter.atTop (nhds 0) := by
      simpa using ((hr_tendsto.pow 2).const_mul 2).mul hlogG
    have ht2 : Filter.Tendsto (fun X : ℝ => 2 * (r X - 1) ^ 2 * (4 * Real.exp 18 + 1))
        Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun X : ℝ => r X - 1) Filter.atTop (nhds 0) := by
        simpa using hr_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using ((hsub.pow 2).const_mul 2).mul_const (4 * Real.exp 18 + 1)
    simpa using ht1.add ht2
  refine squeeze_zero' ?_ ?_ hupper_tendsto
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    unfold blockL2Sq
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · filter_upwards [hS_bdd, hh_atTop.eventually_ge_atTop 3, eventually_ge_atTop (1 : ℝ)]
      with X hSX hh3 hX1
    set Y : ℝ := X ^ θ
    set h : ℕ := ⌊X ^ η⌋₊
    have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by linarith) θ
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hlogh_pos : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < h))
    have hKh_pos : (0 : ℝ) < ((oddPrimesUpTo h).card : ℝ) := by
      have h3mem : 3 ∈ oddPrimesUpTo h :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hh3⟩, Nat.prime_three⟩
      exact_mod_cast Finset.card_pos.mpr ⟨3, h3mem⟩
    have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
      nlinarith [sq_nonneg (a - b)]
    have hpt : ∀ N : ℕ,
        ((Real.log X / ((oddPrimesUpTo h).card : ℝ)) * (smallGoldbachCount h N : ℝ) -
          singularSeries N) ^ 2 ≤
        2 * (r X) ^ 2 * ((Real.log X / (h : ℝ)) * logGoldbachCount h N - singularSeries N) ^ 2 +
        2 * (r X - 1) ^ 2 * (singularSeries N) ^ 2 := by
      intro N
      have heq : (Real.log X / ((oddPrimesUpTo h).card : ℝ)) * (smallGoldbachCount h N : ℝ) -
            singularSeries N =
          r X * ((Real.log X / (h : ℝ)) * logGoldbachCount h N - singularSeries N) +
          (r X - 1) * singularSeries N := by
        dsimp [r, logGoldbachCount, h]
        have hh_ne : ((⌊X ^ η⌋₊ : ℕ) : ℝ) ≠ 0 := ne_of_gt hh_pos
        have hlogh_ne : Real.log ((⌊X ^ η⌋₊ : ℕ) : ℝ) ≠ 0 := ne_of_gt hlogh_pos
        have hKh_ne : ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ) ≠ 0 := ne_of_gt hKh_pos
        field_simp [hh_ne, hlogh_ne, hKh_ne]
        ring
      rw [heq]
      have h1 := hsq2 (r X * ((Real.log X / (h : ℝ)) * logGoldbachCount h N - singularSeries N))
        ((r X - 1) * singularSeries N)
      have h2 : 2 * (r X * ((Real.log X / (h : ℝ)) * logGoldbachCount h N - singularSeries N)) ^ 2 =
          2 * (r X) ^ 2 * ((Real.log X / (h : ℝ)) * logGoldbachCount h N - singularSeries N) ^ 2 := by ring
      have h3 : 2 * ((r X - 1) * singularSeries N) ^ 2 = 2 * (r X - 1) ^ 2 * (singularSeries N) ^ 2 := by ring
      linarith
    have hsum_le : blockL2Sq X Y (fun N =>
        (Real.log X / ((oddPrimesUpTo h).card : ℝ)) * (smallGoldbachCount h N : ℝ) - singularSeries N) ≤
        2 * (r X) ^ 2 * blockL2Sq X Y (fun N =>
          (Real.log X / (h : ℝ)) * logGoldbachCount h N - singularSeries N) +
        2 * (r X - 1) ^ 2 * blockL2Sq X Y singularSeries := by
      unfold blockL2Sq
      have h1 : ∑ N ∈ evenBlock X Y,
          ((Real.log X / ((oddPrimesUpTo h).card : ℝ)) * (smallGoldbachCount h N : ℝ) - singularSeries N) ^ 2 ≤
          2 * (r X) ^ 2 * ∑ N ∈ evenBlock X Y,
            ((Real.log X / (h : ℝ)) * logGoldbachCount h N - singularSeries N) ^ 2 +
          2 * (r X - 1) ^ 2 * ∑ N ∈ evenBlock X Y, (singularSeries N) ^ 2 := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun N _ => hpt N
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / Y)
      linarith
    have h2nn : 0 ≤ 2 * (r X - 1) ^ 2 := by positivity
    nlinarith

/-! ## Step D: Conclusion 2 (`exceptionalEvenCount X (X^θ) h / X^θ → 0`) -/

theorem tendsto_exceptionalEvenCount_div_block
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηθ : η < θ)
    (hWin : BackwardWindowMeanSquare θ η)
    (hU2 : ShortGowersU2Uniformity) :
    Filter.Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ θ) ⌊X ^ η⌋₊ : ℝ) / X ^ θ)
      Filter.atTop (nhds 0) := by
  have hL2 := tendsto_blockL2Sq_normalized_goldbach_sub_singularSeries hθ0 hθ1 hη0 hηθ hWin hU2
  have hc2_pos : 0 < (2 * twinPrimeConst) ^ 2 := sq_pos_of_pos (by linarith [twinPrimeConst_pos])
  have hupper : Filter.Tendsto (fun X : ℝ =>
      blockL2Sq X (X ^ θ) (fun n =>
        (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
          (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n) / (2 * twinPrimeConst) ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using hL2.div_const ((2 * twinPrimeConst) ^ 2)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    set Y : ℝ := X ^ θ
    set h : ℕ := ⌊X ^ η⌋₊
    have hY_pos : 0 < Y := Real.rpow_pos_of_pos (by linarith) θ
    rw [le_div_iff₀ hc2_pos]
    unfold exceptionalEvenCount blockL2Sq
    have hsub : (evenBlock X Y).filter (fun N => smallGoldbachCount h N = 0) ⊆ evenBlock X Y :=
      Finset.filter_subset _ _
    have hsum_ge : (((evenBlock X Y).filter (fun N => smallGoldbachCount h N = 0)).card : ℝ) *
        (2 * twinPrimeConst) ^ 2 ≤
        ∑ N ∈ evenBlock X Y,
          ((Real.log X / ((oddPrimesUpTo h).card : ℝ)) * (smallGoldbachCount h N : ℝ) -
            singularSeries N) ^ 2 := by
      calc (((evenBlock X Y).filter (fun N => smallGoldbachCount h N = 0)).card : ℝ) *
            (2 * twinPrimeConst) ^ 2
          = ∑ _N ∈ (evenBlock X Y).filter (fun N => smallGoldbachCount h N = 0),
              (2 * twinPrimeConst) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ N ∈ (evenBlock X Y).filter (fun N => smallGoldbachCount h N = 0),
              ((Real.log X / ((oddPrimesUpTo h).card : ℝ)) * (smallGoldbachCount h N : ℝ) -
                singularSeries N) ^ 2 := by
            apply Finset.sum_le_sum
            intro N hN
            have h0 : smallGoldbachCount h N = 0 := (Finset.mem_filter.mp hN).2
            rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_sub, neg_sq]
            have hge := singularSeries_ge_two_twinPrimeConst N
            have h2c : 0 ≤ 2 * twinPrimeConst := by linarith [twinPrimeConst_pos]
            nlinarith
        _ ≤ ∑ N ∈ evenBlock X Y,
              ((Real.log X / ((oddPrimesUpTo h).card : ℝ)) * (smallGoldbachCount h N : ℝ) -
                singularSeries N) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / Y)
    have hlhs : (((evenBlock X Y).filter (fun N => smallGoldbachCount h N = 0)).card : ℝ) / Y *
        (2 * twinPrimeConst) ^ 2 =
        (1 / Y) * ((((evenBlock X Y).filter (fun N => smallGoldbachCount h N = 0)).card : ℝ) *
          (2 * twinPrimeConst) ^ 2) := by ring
    linarith

/-! ## Step E: Conclusion 1 (`goldbachPairMoment X (X^θ) h → goldbachConst`) -/

/-- Reverse triangle inequality for `√(blockL2Sq X Y ·)`. -/
private theorem abs_sqrt_blockL2Sq_sub_le {X Y : ℝ} (hY : 0 < Y) (u v : ℕ → ℝ) :
    |Real.sqrt (blockL2Sq X Y u) - Real.sqrt (blockL2Sq X Y v)| ≤
      Real.sqrt (blockL2Sq X Y (fun n => u n - v n)) := by
  have htri : ∀ a b : ℕ → ℝ,
      Real.sqrt (blockL2Sq X Y a) ≤
        Real.sqrt (blockL2Sq X Y (fun n => a n - b n)) + Real.sqrt (blockL2Sq X Y b) := by
    intro a b
    have hnn_a : 0 ≤ blockL2Sq X Y a := by
      unfold blockL2Sq; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnn_b : 0 ≤ blockL2Sq X Y b := by
      unfold blockL2Sq; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnn_d : 0 ≤ blockL2Sq X Y (fun n => a n - b n) := by
      unfold blockL2Sq; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hCS : (∑ n ∈ evenBlock X Y, (a n - b n) * b n) ^ 2 ≤
        (∑ n ∈ evenBlock X Y, (a n - b n) ^ 2) * (∑ n ∈ evenBlock X Y, (b n) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hCS_rt : ∑ n ∈ evenBlock X Y, (a n - b n) * b n ≤
        Real.sqrt (∑ n ∈ evenBlock X Y, (a n - b n) ^ 2) * Real.sqrt (∑ n ∈ evenBlock X Y, (b n) ^ 2) := by
      have hsq_le : (∑ n ∈ evenBlock X Y, (a n - b n) * b n) ^ 2 ≤
          (Real.sqrt (∑ n ∈ evenBlock X Y, (a n - b n) ^ 2) * Real.sqrt (∑ n ∈ evenBlock X Y, (b n) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hCS
      exact le_of_sq_le_sq hsq_le (by positivity)
    have hexp : ∑ n ∈ evenBlock X Y, (a n) ^ 2 =
        ∑ n ∈ evenBlock X Y, (a n - b n) ^ 2 + 2 * ∑ n ∈ evenBlock X Y, (a n - b n) * b n +
        ∑ n ∈ evenBlock X Y, (b n) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    have hsq_le : blockL2Sq X Y a ≤
        (Real.sqrt (blockL2Sq X Y (fun n => a n - b n)) + Real.sqrt (blockL2Sq X Y b)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hnn_d, Real.sq_sqrt hnn_b]
      unfold blockL2Sq
      have hrt_eq : Real.sqrt ((1 / Y) * ∑ n ∈ evenBlock X Y, (a n - b n) ^ 2) *
          Real.sqrt ((1 / Y) * ∑ n ∈ evenBlock X Y, (b n) ^ 2) =
          (1 / Y) * (Real.sqrt (∑ n ∈ evenBlock X Y, (a n - b n) ^ 2) *
            Real.sqrt (∑ n ∈ evenBlock X Y, (b n) ^ 2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have hsqY : Real.sqrt (1 / Y) * Real.sqrt (1 / Y) = 1 / Y :=
          Real.mul_self_sqrt (by positivity)
        calc Real.sqrt (1 / Y) * Real.sqrt (∑ n ∈ evenBlock X Y, (a n - b n) ^ 2) *
              (Real.sqrt (1 / Y) * Real.sqrt (∑ n ∈ evenBlock X Y, (b n) ^ 2))
            = (Real.sqrt (1 / Y) * Real.sqrt (1 / Y)) *
              (Real.sqrt (∑ n ∈ evenBlock X Y, (a n - b n) ^ 2) *
                Real.sqrt (∑ n ∈ evenBlock X Y, (b n) ^ 2)) := by ring
          _ = _ := by rw [hsqY]
      rw [hexp, mul_assoc 2, hrt_eq]
      have hmul := mul_le_mul_of_nonneg_left hCS_rt (by positivity : 0 ≤ 1 / Y)
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  have h1 := htri u v
  have h2 := htri v u
  have hsym : blockL2Sq X Y (fun n => v n - u n) = blockL2Sq X Y (fun n => u n - v n) := by
    unfold blockL2Sq; congr 1; apply Finset.sum_congr rfl; intro n _; ring
  rw [hsym] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `blockL2Sq X (X^θ) singularSeries → goldbachConst` as `X → ∞`. -/
theorem tendsto_blockL2Sq_singularSeries {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Filter.Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) singularSeries)
      Filter.atTop (nhds goldbachConst) := by
  -- Show `√(blockL2Sq X (X^θ) singularSeries) → √goldbachConst`, then square
  suffices hrt : Filter.Tendsto (fun X : ℝ => Real.sqrt (blockL2Sq X (X ^ θ) singularSeries))
      Filter.atTop (nhds (Real.sqrt goldbachConst)) by
    have hsq := hrt.pow 2
    rw [Real.sq_sqrt (le_of_lt goldbachConst_pos)] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    have hnn : 0 ≤ blockL2Sq X (X ^ θ) singularSeries := by
      unfold blockL2Sq; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Real.sq_sqrt hnn
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `w ≥ 3` so that `|√(goldbachPartial w) - √goldbachConst| < ε / 3` and `blockL2Sq (F_W - 𝔖) < (ε/3)^2`
  have hrtC : Filter.Tendsto (fun w : ℕ => Real.sqrt (goldbachPartial w))
      Filter.atTop (nhds (Real.sqrt goldbachConst)) :=
    (Real.continuous_sqrt.tendsto goldbachConst).comp tendsto_goldbachPartial
  obtain ⟨w₁, hw₁⟩ := (Metric.tendsto_atTop.mp hrtC) (ε / 3) (by linarith)
  obtain ⟨w₂, hw₂3, hw₂⟩ := blockL2Sq_primorialApprox_sub_singularSeries_small hθ0 hθ1
    (show (0 : ℝ) < (ε / 3) ^ 2 by positivity)
  let w := max w₁ w₂
  have hw3 : 3 ≤ w := le_trans hw₂3 (le_max_right _ _)
  have hCw : |Real.sqrt (goldbachPartial w) - Real.sqrt goldbachConst| < ε / 3 := by
    have := hw₁ w (le_max_left _ _); rwa [Real.dist_eq] at this
  have hFw_rt : Filter.Tendsto (fun X : ℝ => Real.sqrt (blockL2Sq X (X ^ θ) (primorialApprox w)))
      Filter.atTop (nhds (Real.sqrt (goldbachPartial w))) :=
    (Real.continuous_sqrt.tendsto (goldbachPartial w)).comp (tendsto_blockL2Sq_primorialApprox hθ0 hw3)
  have hFw_ev := (Metric.tendsto_atTop.mp hFw_rt) (ε / 3) (by linarith)
  have hT_ev := hw₂ w (le_max_right _ _)
  have hcomb : ∀ᶠ X : ℝ in Filter.atTop,
      dist (Real.sqrt (blockL2Sq X (X ^ θ) singularSeries)) (Real.sqrt goldbachConst) < ε := by
    filter_upwards [Filter.eventually_atTop.mpr hFw_ev, hT_ev, eventually_ge_atTop (1 : ℝ)]
      with X hFX hTX hX1
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    have htri := abs_sqrt_blockL2Sq_sub_le (X := X) hY_pos (primorialApprox w) singularSeries
    have hrtT : Real.sqrt (blockL2Sq X (X ^ θ) (fun n => primorialApprox w n - singularSeries n)) < ε / 3 := by
      have hnnT : 0 ≤ blockL2Sq X (X ^ θ) (fun n => primorialApprox w n - singularSeries n) := by
        unfold blockL2Sq; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h1 := Real.sqrt_lt_sqrt hnnT hTX
      rwa [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ε / 3)] at h1
    rw [Real.dist_eq] at hFX ⊢
    have h1 := abs_sub_le (Real.sqrt (blockL2Sq X (X ^ θ) singularSeries))
      (Real.sqrt (blockL2Sq X (X ^ θ) (primorialApprox w))) (Real.sqrt goldbachConst)
    have h2 := abs_sub_le (Real.sqrt (blockL2Sq X (X ^ θ) (primorialApprox w)))
      (Real.sqrt (goldbachPartial w)) (Real.sqrt goldbachConst)
    rw [abs_sub_comm] at htri
    linarith
  exact Filter.eventually_atTop.mp hcomb

/-- Expansion of `∑ N ∈ evenBlock X Y, (smallGoldbachCount h N)^2` vs `goldbachPairMoment X Y h`. -/
theorem abs_blockL2Sq_goldbach_sub_pairMoment_le
    {X Y : ℝ} {h : ℕ} (hX : (h : ℝ) + 4 ≤ X) (hY : 0 < Y) (hh : 3 ≤ h) :
    |blockL2Sq X Y (fun N => (Real.log X / ((oddPrimesUpTo h).card : ℝ)) *
        (smallGoldbachCount h N : ℝ)) - goldbachPairMoment X Y h| ≤
      ((Real.log X) ^ 2 / ((oddPrimesUpTo h).card : ℝ)) * (1 + 1 / Y) +
      4 * (Real.log X) ^ 2 * ((h : ℝ) + 1) / Y := by
  let P := oddPrimesUpTo h
  have hP_pos : 0 < P.card := Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hh⟩, Nat.prime_three⟩⟩
  have hKh_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_pos
  have hscale_nn : 0 ≤ (Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2) := by positivity
  -- Expand `∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ)^2`
  have hexp : ∑ N ∈ evenBlock X Y, ((smallGoldbachCount h N : ℝ) ^ 2) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P,
        (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) := by
    have hpt : ∀ N ∈ evenBlock X Y,
        ((smallGoldbachCount h N : ℝ) ^ 2) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, if Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂) then (1 : ℝ) else 0 := by
      intro N hN
      have hNIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1
      have hh_le_N : h ≤ N := by
        have : h + 4 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
        omega
      have hG : (smallGoldbachCount h N : ℝ) = ∑ p ∈ P, if Nat.Prime (N - p) then (1 : ℝ) else 0 := by
        unfold smallGoldbachCount
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp only [Finset.mem_filter, P, oddPrimesUpTo, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨h3, hph⟩, hp⟩, _, hNp⟩; exact ⟨⟨⟨h3, hph⟩, hp⟩, hNp⟩
        · rintro ⟨⟨⟨h3, hph⟩, hp⟩, hNp⟩; exact ⟨⟨⟨h3, hph⟩, hp⟩, by omega, hNp⟩
      rw [hG, sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro p₁ _
      apply Finset.sum_congr rfl; intro p₂ _
      by_cases h1 : Nat.Prime (N - p₁) <;> by_cases h2 : Nat.Prime (N - p₂) <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p₂ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Split `∑ p₁ ∈ P, ∑ p₂ ∈ P` into diagonal `p₁ = p₂`, upper `p₁ < p₂`, and lower `p₂ < p₁`
  have hsplit_diag : ∑ p₁ ∈ P, ∑ p₂ ∈ P,
      (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) =
      (∑ p ∈ P, (((evenBlock X Y).filter fun N => Nat.Prime (N - p)).card : ℝ)) +
      2 * ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·),
        (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) := by
    -- Split `P` into `{p₁}`, `{p₂ | p₁ < p₂}`, `{p₂ | p₂ < p₁}`
    have hrow : ∀ p₁ ∈ P,
        ∑ p₂ ∈ P, (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) =
        (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁)).card : ℝ) +
        (∑ p₂ ∈ P.filter (p₁ < ·),
          (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ)) +
        (∑ p₂ ∈ P.filter (· < p₁),
          (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ)) := by
      intro p₁ hp₁
      rw [← Finset.add_sum_erase _ _ hp₁]
      have hdiag : ((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₁)).card =
          ((evenBlock X Y).filter fun N => Nat.Prime (N - p₁)).card := by
        congr 1; ext N; simp
      rw [hdiag]
      have hpart : P.erase p₁ = P.filter (p₁ < ·) ∪ P.filter (· < p₁) := by
        ext p₂; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hp₂⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨hp₂, hlt⟩
          · exact Or.inl ⟨hp₂, hgt⟩
        · rintro (⟨hp₂, hgt⟩ | ⟨hp₂, hlt⟩) <;> exact ⟨by omega, hp₂⟩
      have hdisj : Disjoint (P.filter (p₁ < ·)) (P.filter (· < p₁)) := by
        rw [Finset.disjoint_filter]; intro p₂ _ h1 h2; omega
      rw [hpart, Finset.sum_union hdisj, add_assoc]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib]
    -- Show lower sum equals upper sum by swapping `(p₁, p₂)`
    have hsym : ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (· < p₁),
        (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·),
        (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p₁ _
      apply Finset.sum_congr rfl; intro p₂ _
      split_ifs
      · congr 2; ext N; simp only [Finset.mem_filter]; tauto
      · rfl
    rw [hsym]; ring
  -- Express `∑ d ∈ Icc 1 h, smallPrimePairCount h d * blockPrimePairCount X Y d` as `∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·), blockPrimePairCount X Y (p₂ - p₁)`
  have hmoment_eq : ∑ d ∈ Finset.Icc 1 h,
      (smallPrimePairCount h d : ℝ) * (blockPrimePairCount X Y d : ℝ) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·), (blockPrimePairCount X Y (p₂ - p₁) : ℝ) := by
    have h1 : ∑ d ∈ Finset.Icc 1 h, (smallPrimePairCount h d : ℝ) * (blockPrimePairCount X Y d : ℝ) =
        ∑ d ∈ Finset.Icc 1 h, ∑ p₁ ∈ P,
          if p₁ + d ∈ P then (blockPrimePairCount X Y d : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro d _
      unfold smallPrimePairCount
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p₁ hp₁
    have hp1h : p₁ ≤ h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ => p₁ + d) ?_ ?_ ?_ ?_
    · intro d hd
      have ⟨hdIcc, hmem⟩ := Finset.mem_filter.mp hd
      have hd1 := (Finset.mem_Icc.mp hdIcc).1
      exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
    · intro d₁ _ d₂ _ heq; omega
    · intro p₂ hp₂
      have ⟨hp2P, hlt⟩ := Finset.mem_filter.mp hp₂
      have hp2h : p₂ ≤ h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2P).1).2
      refine ⟨p₂ - p₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have : p₁ + (p₂ - p₁) = p₂ := by omega
      rwa [this]
    · intro d _; congr 2; omega
  -- For each `p₁ < p₂` in `P`, compare `#{N ∈ evenBlock X Y : (N - p₁).Prime ∧ (N - p₂).Prime}`
  -- with `blockPrimePairCount X Y (p₂ - p₁)` up to `2 * (h + 1)`
  have hpair_diff : ∀ p₁ ∈ P, ∀ p₂ ∈ P.filter (p₁ < ·),
      |(((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) -
        (blockPrimePairCount X Y (p₂ - p₁) : ℝ)| ≤ 2 * ((h : ℝ) + 1) := by
    intro p₁ hp₁ p₂ hp₂
    have ⟨hp2P, hlt⟩ := Finset.mem_filter.mp hp₂
    have hp1_odd : 3 ≤ p₁ ∧ p₁ ≤ h ∧ p₁.Prime := by
      have h1 := Finset.mem_filter.mp hp₁; have h2 := Finset.mem_Icc.mp h1.1; exact ⟨h2.1, h2.2, h1.2⟩
    have hp2_odd : 3 ≤ p₂ ∧ p₂ ≤ h ∧ p₂.Prime := by
      have h1 := Finset.mem_filter.mp hp2P; have h2 := Finset.mem_Icc.mp h1.1; exact ⟨h2.1, h2.2, h1.2⟩
    let d := p₂ - p₁
    -- Biject `A = {N ∈ evenBlock X Y | (N - p₁).Prime ∧ (N - p₂).Prime}` via `N ↦ N - p₂`
    -- into `A' = {q ∈ intBlock (X - p₂) Y | q.Prime ∧ (q + d).Prime}`!
    have hcardA : ((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card =
        ((intBlock (X - (p₂ : ℝ)) Y).filter fun q => q.Prime ∧ (q + d).Prime).card := by
      have hfl_sub1 : ⌊X - (p₂ : ℝ)⌋₊ = ⌊X⌋₊ - p₂ := by
        have h1 : X - (p₂ : ℝ) + (p₂ : ℝ) = X := by ring
        have h2 := Nat.floor_add_natCast (show 0 ≤ X - (p₂ : ℝ) by
          have : (p₂ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hp2_odd.2.1
          linarith) p₂
        rw [h1] at h2; omega
      have hfl_sub2 : ⌊X - (p₂ : ℝ) + Y⌋₊ = ⌊X + Y⌋₊ - p₂ := by
        have h1 : (X - (p₂ : ℝ) + Y) + (p₂ : ℝ) = X + Y := by ring
        have h2 := Nat.floor_add_natCast (show 0 ≤ X - (p₂ : ℝ) + Y by
          have : (p₂ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hp2_odd.2.1
          linarith) p₂
        rw [h1] at h2; omega
      have hp2_le_fl : p₂ + 4 ≤ ⌊X⌋₊ := by
        have : h + 4 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
        omega
      refine Finset.card_bij (fun N _ => N - p₂) ?_ ?_ ?_
      · intro N hN
        have ⟨hNEv, hP1, hP2⟩ := Finset.mem_filter.mp hN
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hNEv).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hP2, ?_⟩
        · rw [hfl_sub1]; omega
        · rw [hfl_sub2]; omega
        · have : N - p₂ + d = N - p₁ := by dsimp [d]; omega
          rwa [this]
      · intro N₁ hN₁ N₂ hN₂ heq
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hN₁).1).1).1
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hN₂).1).1).1
        omega
      · intro q hq
        have ⟨hqIoc, hqP, hqdP⟩ := Finset.mem_filter.mp hq
        have ⟨hq1, hq2⟩ := Finset.mem_Ioc.mp hqIoc
        rw [hfl_sub1] at hq1; rw [hfl_sub2] at hq2
        have hq_ge3 : 3 ≤ q := by omega
        have hq_odd : Odd q := hqP.odd_of_ne_two (by omega)
        have hp2_is_odd : Odd p₂ := hp2_odd.2.2.odd_of_ne_two (by omega)
        have hev : Even (q + p₂) := Odd.add_odd hq_odd hp2_is_odd
        refine ⟨q + p₂, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hev⟩, ?_, ?_⟩, by omega⟩
        · have : q + p₂ - p₁ = q + d := by dsimp [d]; omega
          rwa [this]
        · simpa using hqP
    rw [hcardA]
    unfold blockPrimePairCount
    -- Compare `|S₁| - |S₂|` via symmetric difference `|S₁ \ S₂| + |S₂ \ S₁| ≤ 2 * p₂ ≤ 2 * (h + 1)`
    let S₁ := (intBlock (X - (p₂ : ℝ)) Y).filter fun q => q.Prime ∧ (q + d).Prime
    let S₂ := (intBlock X Y).filter fun q => q.Prime ∧ (q + d).Prime
    have hfl_sub1 : ⌊X - (p₂ : ℝ)⌋₊ = ⌊X⌋₊ - p₂ := by
      have h1 : X - (p₂ : ℝ) + (p₂ : ℝ) = X := by ring
      have h2 := Nat.floor_add_natCast (show 0 ≤ X - (p₂ : ℝ) by
        have : (p₂ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hp2_odd.2.1
        linarith) p₂
      rw [h1] at h2; omega
    have hfl_sub2 : ⌊X - (p₂ : ℝ) + Y⌋₊ = ⌊X + Y⌋₊ - p₂ := by
      have h1 : (X - (p₂ : ℝ) + Y) + (p₂ : ℝ) = X + Y := by ring
      have h2 := Nat.floor_add_natCast (show 0 ≤ X - (p₂ : ℝ) + Y by
        have : (p₂ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hp2_odd.2.1
        linarith) p₂
      rw [h1] at h2; omega
    have hsdiff1 : (S₁ \ S₂).card ≤ p₂ := by
      have hsub : S₁ \ S₂ ⊆ Finset.Ioc (⌊X⌋₊ - p₂) ⌊X⌋₊ := by
        intro q hq
        have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hq
        have ⟨hIoc1, hP1⟩ := Finset.mem_filter.mp h1
        have hnot : ¬ (q ∈ intBlock X Y) := fun hm => h2 (Finset.mem_filter.mpr ⟨hm, hP1⟩)
        unfold intBlock at hIoc1 hnot
        rw [Finset.mem_Ioc, hfl_sub1, hfl_sub2] at hIoc1
        rw [Finset.mem_Ioc] at hnot
        exact Finset.mem_Ioc.mpr ⟨hIoc1.1, by omega⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
    have hsdiff2 : (S₂ \ S₁).card ≤ p₂ := by
      have hsub : S₂ \ S₁ ⊆ Finset.Ioc (⌊X + Y⌋₊ - p₂) ⌊X + Y⌋₊ := by
        intro q hq
        have ⟨h2, h1⟩ := Finset.mem_sdiff.mp hq
        have ⟨hIoc2, hP2⟩ := Finset.mem_filter.mp h2
        have hnot : ¬ (q ∈ intBlock (X - (p₂ : ℝ)) Y) := fun hm => h1 (Finset.mem_filter.mpr ⟨hm, hP2⟩)
        unfold intBlock at hIoc2 hnot
        rw [Finset.mem_Ioc] at hIoc2
        rw [Finset.mem_Ioc, hfl_sub1, hfl_sub2] at hnot
        exact Finset.mem_Ioc.mpr ⟨by omega, hIoc2.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
    have hcard_le1 : S₁.card ≤ S₂.card + (S₁ \ S₂).card := by
      have hsub : S₁ ⊆ S₂ ∪ (S₁ \ S₂) := fun x hx =>
        if h : x ∈ S₂ then Finset.mem_union_left _ h else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard_le2 : S₂.card ≤ S₁.card + (S₂ \ S₁).card := by
      have hsub : S₂ ⊆ S₁ ∪ (S₂ \ S₁) := fun x hx =>
        if h : x ∈ S₁ then Finset.mem_union_left _ h else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hp2_le_h : (p₂ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hp2_odd.2.1
    have h1R : (S₁.card : ℝ) - (S₂.card : ℝ) ≤ (p₂ : ℝ) := by
      have : (S₁.card : ℝ) ≤ (S₂.card : ℝ) + ((S₁ \ S₂).card : ℝ) := by exact_mod_cast hcard_le1
      have : ((S₁ \ S₂).card : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hsdiff1
      linarith
    have h2R : (S₂.card : ℝ) - (S₁.card : ℝ) ≤ (p₂ : ℝ) := by
      have : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + ((S₂ \ S₁).card : ℝ) := by exact_mod_cast hcard_le2
      have : ((S₂ \ S₁).card : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hsdiff2
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Combine diagonal + off-diagonal boundary error
  have hL2_eq : blockL2Sq X Y (fun N => (Real.log X / (P.card : ℝ)) * (smallGoldbachCount h N : ℝ)) =
      ((Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2)) *
        ∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ) ^ 2 := by
    unfold blockL2Sq
    simp_rw [mul_pow, ← Finset.mul_sum]
    field_simp [ne_of_gt hY, ne_of_gt hKh_pos]
  rw [hL2_eq, hexp, hsplit_diag]
  unfold goldbachPairMoment
  rw [hmoment_eq]
  have hdiff_eq : ((Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2)) *
        ((∑ p ∈ P, (((evenBlock X Y).filter fun N => Nat.Prime (N - p)).card : ℝ)) +
         2 * ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·),
           (((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ)) -
      (2 * (Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2)) *
        ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·), (blockPrimePairCount X Y (p₂ - p₁) : ℝ) =
      ((Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2)) *
        (∑ p ∈ P, (((evenBlock X Y).filter fun N => Nat.Prime (N - p)).card : ℝ)) +
      (2 * (Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2)) *
        ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·),
          ((((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) -
            (blockPrimePairCount X Y (p₂ - p₁) : ℝ)) := by
    simp_rw [Finset.sum_sub_distrib]; ring
  rw [hdiff_eq]
  -- Bound diagonal term
  have hdiag_le : |((Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2)) *
      (∑ p ∈ P, (((evenBlock X Y).filter fun N => Nat.Prime (N - p)).card : ℝ))| ≤
      ((Real.log X) ^ 2 / (P.card : ℝ)) * (1 + 1 / Y) := by
    rw [abs_of_nonneg (mul_nonneg hscale_nn (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))]
    have hcard_le : ∀ p ∈ P, (((evenBlock X Y).filter fun N => Nat.Prime (N - p)).card : ℝ) ≤ Y + 1 := by
      intro p _
      have hsub : (evenBlock X Y).filter (fun N => Nat.Prime (N - p)) ⊆ intBlock X Y :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have h1 : (((evenBlock X Y).filter fun N => Nat.Prime (N - p)).card : ℝ) ≤ ((intBlock X Y).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have h2 : ((intBlock X Y).card : ℝ) ≤ Y + 1 := by
        unfold intBlock; rw [Nat.card_Ioc]
        have hmono : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_mono (by linarith)
        rw [Nat.cast_sub hmono]
        linarith [Nat.floor_le (show 0 ≤ X + Y by linarith), Nat.lt_floor_add_one X]
      linarith
    have hsum_le : ∑ p ∈ P, (((evenBlock X Y).filter fun N => Nat.Prime (N - p)).card : ℝ) ≤
        (P.card : ℝ) * (Y + 1) := by
      calc _ ≤ ∑ _p ∈ P, (Y + 1) := Finset.sum_le_sum hcard_le
        _ = (P.card : ℝ) * (Y + 1) := by simp [nsmul_eq_mul]; ring
    have hmul := mul_le_mul_of_nonneg_left hsum_le hscale_nn
    refine le_trans hmul (le_of_eq ?_)
    field_simp [ne_of_gt hY, ne_of_gt hKh_pos]
  -- Bound off-diagonal boundary term
  have hoff_le : |(2 * (Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2)) *
      ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·),
        ((((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) -
          (blockPrimePairCount X Y (p₂ - p₁) : ℝ))| ≤
      4 * (Real.log X) ^ 2 * ((h : ℝ) + 1) / Y := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2))]
    have hsum_abs : |∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·),
        ((((evenBlock X Y).filter fun N => Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) -
          (blockPrimePairCount X Y (p₂ - p₁) : ℝ))| ≤
        (P.card : ℝ) ^ 2 * (2 * ((h : ℝ) + 1)) := by
      calc |∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·), _|
          ≤ ∑ p₁ ∈ P, |∑ p₂ ∈ P.filter (p₁ < ·), _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (p₁ < ·), |(((evenBlock X Y).filter fun N =>
              Nat.Prime (N - p₁) ∧ Nat.Prime (N - p₂)).card : ℝ) -
              (blockPrimePairCount X Y (p₂ - p₁) : ℝ)| :=
            Finset.sum_le_sum fun p₁ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p₁ ∈ P, ∑ _p₂ ∈ P.filter (p₁ < ·), (2 * ((h : ℝ) + 1)) :=
            Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hpair_diff p₁ hp₁ p₂ hp₂
        _ ≤ ∑ _p₁ ∈ P, (P.card : ℝ) * (2 * ((h : ℝ) + 1)) := by
            apply Finset.sum_le_sum; intro p₁ _
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
        _ = (P.card : ℝ) ^ 2 * (2 * ((h : ℝ) + 1)) := by simp [nsmul_eq_mul]; ring
    have hmul := mul_le_mul_of_nonneg_left hsum_abs
      (by positivity : 0 ≤ 2 * (Real.log X) ^ 2 / (Y * (P.card : ℝ) ^ 2))
    refine le_trans hmul (le_of_eq ?_)
    field_simp [ne_of_gt hY, ne_of_gt hKh_pos]; ring
  exact le_trans (abs_add_le _ _) (add_le_add hdiag_le hoff_le)

/-- **Conclusion 1 of Release-1 Root 1:**
`goldbachPairMoment X (X^θ) ⌊X^η⌋₊ → goldbachConst`. -/
theorem tendsto_goldbachPairMoment
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηθ : η < θ)
    (hWin : BackwardWindowMeanSquare θ η)
    (hU2 : ShortGowersU2Uniformity) :
    Filter.Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) ⌊X ^ η⌋₊)
      Filter.atTop (nhds goldbachConst) := by
  -- First, `blockL2Sq X (X^θ) ((log X / K_h) * G) → goldbachConst` by Conclusion 3 + `tendsto_blockL2Sq_singularSeries`
  have hL2_err := tendsto_blockL2Sq_normalized_goldbach_sub_singularSeries hθ0 hθ1 hη0 hηθ hWin hU2
  have hL2_S := tendsto_blockL2Sq_singularSeries hθ0 hθ1
  have hL2_G : Filter.Tendsto (fun X : ℝ =>
      blockL2Sq X (X ^ θ) (fun N =>
        (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) * (smallGoldbachCount ⌊X ^ η⌋₊ N : ℝ)))
      Filter.atTop (nhds goldbachConst) := by
    suffices hrt : Filter.Tendsto (fun X : ℝ =>
        Real.sqrt (blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) * (smallGoldbachCount ⌊X ^ η⌋₊ N : ℝ))))
        Filter.atTop (nhds (Real.sqrt goldbachConst)) by
      have hsq := hrt.pow 2
      rw [Real.sq_sqrt (le_of_lt goldbachConst_pos)] at hsq
      refine hsq.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
      have hnn : 0 ≤ blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) * (smallGoldbachCount ⌊X ^ η⌋₊ N : ℝ)) := by
        unfold blockL2Sq; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact Real.sq_sqrt hnn
    have hrtS : Filter.Tendsto (fun X : ℝ => Real.sqrt (blockL2Sq X (X ^ θ) singularSeries))
        Filter.atTop (nhds (Real.sqrt goldbachConst)) :=
      (Real.continuous_sqrt.tendsto goldbachConst).comp hL2_S
    have hrtE : Filter.Tendsto (fun X : ℝ =>
        Real.sqrt (blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) * (smallGoldbachCount ⌊X ^ η⌋₊ N : ℝ) -
          singularSeries N))) Filter.atTop (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hL2_err
      simpa [Function.comp_def] using h1
    have hdiff0 : Filter.Tendsto (fun X : ℝ =>
        Real.sqrt (blockL2Sq X (X ^ θ) (fun N =>
          (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) * (smallGoldbachCount ⌊X ^ η⌋₊ N : ℝ))) -
        Real.sqrt (blockL2Sq X (X ^ θ) singularSeries)) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hrtE
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
      simpa [Real.norm_eq_abs] using abs_sqrt_blockL2Sq_sub_le hY_pos
        (fun N => (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) * (smallGoldbachCount ⌊X ^ η⌋₊ N : ℝ))
        singularSeries
    simpa using hdiff0.add hrtS
  -- Second, `blockL2Sq X (X^θ) ((log X / K_h) * G) - goldbachPairMoment X (X^θ) h → 0`
  have hh_atTop : Filter.Tendsto (fun X : ℝ => ⌊X ^ η⌋₊) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro n
    obtain ⟨X₀, hX₀⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hη0) (n : ℝ)
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  have herr1 : Filter.Tendsto
      (fun X : ℝ => ((Real.log X) ^ 2 / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) * (1 + 1 / X ^ θ))
      Filter.atTop (nhds 0) := by
    -- `(log X)^2 / K_h = ((log X)^2 * log h / h) * (h / (log h * K_h)) → 0 * 1 = 0`
    have hr : Filter.Tendsto (fun X : ℝ =>
        ((⌊X ^ η⌋₊ : ℝ) / Real.log (⌊X ^ η⌋₊ : ℝ)) / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 := (tendsto_oddPrimesUpTo_card_div_pnt.comp hh_atTop).inv₀ (by norm_num)
      simp only [inv_one] at h1
      exact h1.congr fun X => by simp only [Function.comp_apply]; rw [inv_div]
    have hlog3 : Filter.Tendsto (fun X : ℝ => 2 * ((Real.log X) ^ 3 / X ^ η)) Filter.atTop (nhds 0) := by
      have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < η / 3 by linarith)).tendsto_div_nhds_zero
      have hpow := hlo.pow 3
      simp only [zero_pow (by norm_num : 3 ≠ 0)] at hpow
      have h3 : Filter.Tendsto (fun X : ℝ => (Real.log X) ^ 3 / X ^ η) Filter.atTop (nhds 0) := by
        refine hpow.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
        rw [div_pow, ← Real.rpow_natCast (X ^ (η / 3)) 3, ← Real.rpow_mul (le_of_lt hX)]
        congr 2; push_cast; ring
      simpa using h3.const_mul 2
    have h1Y : Filter.Tendsto (fun X : ℝ => 1 + 1 / X ^ θ) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_rpow_atTop hθ0))
    have hprod : Filter.Tendsto (fun X : ℝ =>
        (2 * ((Real.log X) ^ 3 / X ^ η)) *
        (((⌊X ^ η⌋₊ : ℝ) / Real.log (⌊X ^ η⌋₊ : ℝ)) / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
        (1 + 1 / X ^ θ)) Filter.atTop (nhds 0) := by
      simpa using (hlog3.mul hr).mul h1Y
    refine squeeze_zero' ?_ ?_ hprod
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
      positivity
    · filter_upwards [hh_atTop.eventually_ge_atTop 3, eventually_ge_atTop (2 : ℝ)] with X hh3 hX2
      set h := ⌊X ^ η⌋₊
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hlogh_pos : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < h))
      have hKh_pos : (0 : ℝ) < ((oddPrimesUpTo h).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, hh3⟩, Nat.prime_three⟩⟩
      have hXη_le_X : X ^ η ≤ X := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (le_trans (le_of_lt hηθ) hθ1)
      have hlogh_le : Real.log (h : ℝ) ≤ Real.log X :=
        Real.log_le_log hh_pos (le_trans (Nat.floor_le (by positivity)) hXη_le_X)
      have hXη_le_2h : X ^ η ≤ 2 * (h : ℝ) := by
        have hlt := Nat.lt_floor_add_one (X ^ η)
        have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
        linarith
      have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
      have hrew : (Real.log X) ^ 2 / ((oddPrimesUpTo h).card : ℝ) =
          ((Real.log X) ^ 2 * Real.log (h : ℝ) / (h : ℝ)) *
          (((h : ℝ) / Real.log (h : ℝ)) / ((oddPrimesUpTo h).card : ℝ)) := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hlogh_pos, ne_of_gt hKh_pos]
      rw [hrew]
      have hbound : (Real.log X) ^ 2 * Real.log (h : ℝ) / (h : ℝ) ≤ 2 * ((Real.log X) ^ 3 / X ^ η) := by
        have h1 : (Real.log X) ^ 2 * Real.log (h : ℝ) ≤ (Real.log X) ^ 3 := by
          have : (Real.log X) ^ 3 = (Real.log X) ^ 2 * Real.log X := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hlogh_le (sq_nonneg _)
        have h2 : 1 / (h : ℝ) ≤ 2 / X ^ η := by
          rw [div_le_div_iff₀ hh_pos (Real.rpow_pos_of_pos (by linarith) η)]; linarith
        have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
        calc (Real.log X) ^ 2 * Real.log (h : ℝ) / (h : ℝ)
            = ((Real.log X) ^ 2 * Real.log (h : ℝ)) * (1 / (h : ℝ)) := by ring
          _ ≤ (Real.log X) ^ 3 * (2 / X ^ η) := h3
          _ = 2 * ((Real.log X) ^ 3 / X ^ η) := by ring
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbound (by positivity)) (by positivity)
  have herr2 : Filter.Tendsto (fun X : ℝ => 4 * (Real.log X) ^ 2 * ((⌊X ^ η⌋₊ : ℝ) + 1) / X ^ θ)
      Filter.atTop (nhds 0) := by
    have hgap : 0 < θ - η := by linarith
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (θ - η) / 2 by linarith)).tendsto_div_nhds_zero
    have hpow := hlo.pow 2
    simp only [zero_pow (by norm_num : 2 ≠ 0)] at hpow
    have h8 : Filter.Tendsto (fun X : ℝ => 8 * ((Real.log X) ^ 2 / X ^ (θ - η))) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun X : ℝ => (Real.log X) ^ 2 / X ^ (θ - η)) Filter.atTop (nhds 0) := by
        refine hpow.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
        rw [div_pow, ← Real.rpow_natCast (X ^ ((θ - η) / 2)) 2, ← Real.rpow_mul (le_of_lt hX)]
        congr 2; push_cast; ring
      simpa using h2.const_mul 8
    refine squeeze_zero' ?_ ?_ h8
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
      positivity
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
      have hX_pos : 0 < X := by linarith
      have hXη_ge1 : 1 ≤ X ^ η := Real.one_le_rpow (by linarith) (le_of_lt hη0)
      have hfl : (⌊X ^ η⌋₊ : ℝ) + 1 ≤ 2 * X ^ η := by
        have := Nat.floor_le (by positivity : 0 ≤ X ^ η); linarith
      have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos hX_pos θ
      have hrpow_div : X ^ η / X ^ θ = 1 / X ^ (θ - η) := by
        rw [one_div, ← Real.rpow_neg (le_of_lt hX_pos), ← Real.rpow_sub hX_pos]
        congr 1; ring
      calc 4 * (Real.log X) ^ 2 * ((⌊X ^ η⌋₊ : ℝ) + 1) / X ^ θ
          ≤ 4 * (Real.log X) ^ 2 * (2 * X ^ η) / X ^ θ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfl (by positivity)) (le_of_lt hY_pos)
        _ = 8 * (Real.log X) ^ 2 * (X ^ η / X ^ θ) := by ring
        _ = 8 * ((Real.log X) ^ 2 / X ^ (θ - η)) := by rw [hrpow_div]; ring
  have hdiff_tendsto : Filter.Tendsto (fun X : ℝ =>
      blockL2Sq X (X ^ θ) (fun N =>
        (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) * (smallGoldbachCount ⌊X ^ η⌋₊ N : ℝ)) -
      goldbachPairMoment X (X ^ θ) ⌊X ^ η⌋₊) Filter.atTop (nhds 0) := by
    have hsum_err : Filter.Tendsto (fun X : ℝ =>
        ((Real.log X) ^ 2 / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) * (1 + 1 / X ^ θ) +
        4 * (Real.log X) ^ 2 * ((⌊X ^ η⌋₊ : ℝ) + 1) / X ^ θ) Filter.atTop (nhds 0) := by
      simpa using herr1.add herr2
    refine squeeze_zero_norm' ?_ hsum_err
    have hX_big : ∀ᶠ X : ℝ in Filter.atTop, (⌊X ^ η⌋₊ : ℝ) + 4 ≤ X := by
      have hsub : Filter.Tendsto (fun X : ℝ => X ^ (η - 1)) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < -(η - 1)) |>.congr (fun X => by ring_nf)
      have hhalf := hsub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hhalf, eventually_ge_atTop (10 : ℝ)] with X hXr hX10
      have hX_pos : 0 < X := by linarith
      have hXη_le : X ^ η ≤ (1 / 2) * X := by
        have hmul : X ^ η = X ^ (η - 1) * X := by
          rw [← Real.rpow_add_one (ne_of_gt hX_pos)]; congr 1; ring
        rw [hmul]; nlinarith
      linarith [Nat.floor_le (by positivity : 0 ≤ X ^ η)]
    filter_upwards [hX_big, hh_atTop.eventually_ge_atTop 3, eventually_ge_atTop (1 : ℝ)]
      with X hXb hh3 hX1
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    simpa [Real.norm_eq_abs] using abs_blockL2Sq_goldbach_sub_pairMoment_le hXb hY_pos hh3
  have hfinal := hL2_G.sub hdiff_tendsto
  simp only [sub_zero] at hfinal
  exact hfinal.congr fun X => by ring

/-- **Release-1 Root 1 (proved):** Theorem 1 + representation-count corollary from
`BackwardWindowMeanSquare θ η` and `ShortGowersU2Uniformity`. -/
theorem goldbachSmallSummand_asymptotic_of_windowAndU2_proved
    {θ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hηθ : η < θ)
    (hWin : BackwardWindowMeanSquare θ η)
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
  ⟨tendsto_goldbachPairMoment hθ0 hθ1 hη0 hηθ hWin hU2,
   tendsto_exceptionalEvenCount_div_block hθ0 hθ1 hη0 hηθ hWin hU2,
   tendsto_blockL2Sq_normalized_goldbach_sub_singularSeries hθ0 hθ1 hη0 hηθ hWin hU2⟩

end Goldbach
