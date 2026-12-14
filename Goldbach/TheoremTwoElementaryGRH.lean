module
public import Goldbach.PairProjectionsGRH
public import Goldbach.PairTheoremTwoCoefficient
public import Goldbach.PairSecondMoment
public import Goldbach.PairSievePrimeCount
public import Goldbach.PairCutoffScale
public import Goldbach.PairGapMoment
public import Goldbach.PairWeightClassTransfer
public import Goldbach.SquaredCutoffChoice
public import Goldbach.SquaredDivisorPrescribedClasses
public import Goldbach.SquaredDivisorPrescribedPairs
@[expose] public section

/-!
# Unconditional Theorem 2 (`1/2 < θ ≤ 1`, Coefficient `θ/4`) and Proposition C.1 (Density-One Criterion)

1. Extends the squared-divisor majorant branch from `θ ≤ 2/3` to ALL `0 < θ ≤ 1`,
   combining it with `smallGoldbachCountProjections_grh` (`1/2 < θ ≤ 1`) to obtain
   `θ/4 ≤ liminf` and `limsup M(X; h) ≤ 4 C / θ` for every `1/2 < θ ≤ 1`
   (including `3/16` at `θ = 3/4` and `1/4` at `θ = 1`).
2. Proves Proposition C.1: for every `1/2 < θ ≤ 1`, every supercritical cutoff
   `h/(L log L) → ∞` with `h ≤ L^2`, and every threshold `0 ≤ t(X) = o(K_h / L)`,
   if `limsup M(X; h) ≤ goldbachConst`, then `M(X; h) → goldbachConst`,
   `#{N ∈ evenBlock : G(N; h) ≤ t(X)} / |evenBlock| → 0`, and
   `exceptionalEvenCount / |evenBlock| → 0`.
-/

namespace Goldbach
open Finset Filter
open scoped Topology

/-! ## Part 1: Supercritical cutoff helpers and distinct-prime gap mean under GRH -/

theorem oddPrimeCount_tendsto_atTop_of_supercriticalCutoff (h : ℝ → ℕ)
    (hlarge : Tendsto (fun X : ℝ => (h X : ℝ) /
      (Real.log X * Real.log (Real.log X))) atTop atTop) :
    Tendsto (fun X : ℝ => ((oddPrimesUpTo (h X)).card : ℝ) / Real.log X) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  let c := max (B + 1) 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hcB : B < c := (show B < B + 1 by linarith).trans_le (le_max_left _ _)
  have hmean := (tendsto_oddPrimeCount_criticalCutoff c hc).comp Real.tendsto_log_atTop
  have hμ := (tendsto_order.1 hmean).1 B hcB
  filter_upwards [hμ, hlarge.eventually_ge_atTop c,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with X hM hH hL
  have hLpos : 0 < Real.log X := by linarith
  have hll : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  have hheight : c * Real.log X * Real.log (Real.log X) ≤ (h X : ℝ) := by
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos hLpos hll)).mp hH
  have hcut : ⌊c * Real.log X * Real.log (Real.log X)⌋₊ ≤ h X := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono hheight
  have hmono : (oddPrimesUpTo ⌊c * Real.log X * Real.log (Real.log X)⌋₊).card ≤
      (oddPrimesUpTo (h X)).card :=
    card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hcut))
  exact hM.le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmono) hLpos.le)

theorem cutoff_tendsto_atTop_of_supercritical (h : ℝ → ℕ)
    (hμ : Tendsto (fun X : ℝ => ((oddPrimesUpTo (h X)).card : ℝ) / Real.log X) atTop atTop) :
    Tendsto h atTop atTop := by
  have hK : Tendsto (fun X => ((oddPrimesUpTo (h X)).card : ℝ)) atTop atTop := by
    refine (hμ.atTop_mul_atTop₀ Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    exact div_mul_cancel₀ _ (Real.log_pos hX).ne'
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [hK.eventually_ge_atTop (n : ℝ)] with X hX
  have hk : n ≤ (oddPrimesUpTo (h X)).card := by exact_mod_cast hX
  refine hk.trans ((card_filter_le _ _).trans ?_)
  rw [Nat.card_Icc]
  omega

private def complementResidue (M b c : ℕ) : ℕ := (b + M - c) % M

private theorem complementResidue_lt {M : ℕ} (hM : 0 < M) (b c : ℕ) :
    complementResidue M b c < M := Nat.mod_lt _ hM

private theorem complementResidue_sum {M b c : ℕ} (hM : 0 < M) (hb : b < M) (hc : c < M) :
    (c + complementResidue M b c) % M = b := by
  apply (add_mod_eq_iff_complement M b c _ hM hb).mpr
  rw [complementResidue, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (Nat.mod_lt _ hM)]

private theorem complementResidue_involutive {M b c : ℕ} (hM : 0 < M) (hb : b < M) (hc : c < M) :
    complementResidue M b (complementResidue M b c) = c := by
  have h := complementResidue_sum hM hb hc
  rw [add_comm] at h
  have hc' := (add_mod_eq_iff_complement M b (complementResidue M b c) c hM hb).mp h
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (complementResidue_lt hM b c)] at hc'
  exact hc'.symm

private theorem coprime_mod_left (q M : ℕ) : (q % M).Coprime M ↔ q.Coprime M := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [Nat.gcd_comm (q % M) M, Nat.gcd_rec, Nat.mod_mod,
    ← Nat.gcd_rec M q, Nat.gcd_comm M q]

private theorem reducedClassMass_complement_symm {M a b : ℕ} (ha : a < M) (hb : b < M) :
    reducedClassMass M (complementResidue M a b) = reducedClassMass M (complementResidue M b a) := by
  have hG (u v : ℕ) (h : u + v = 2 * M) : Nat.gcd u M ∣ Nat.gcd v M := by
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    rw [show v = 2 * M - u by omega]
    exact Nat.dvd_sub ((Nat.gcd_dvd_right u M).trans (dvd_mul_left M 2)) (Nat.gcd_dvd_left _ _)
  have hsum : (a + M - b) + (b + M - a) = 2 * M := by omega
  have hGcd : Nat.gcd (a + M - b) M = Nat.gcd (b + M - a) M :=
    Nat.dvd_antisymm (hG _ _ hsum) (hG _ _ (by rwa [add_comm]))
  rw [reducedClassMass, reducedClassMass, complementResidue, complementResidue,
    if_congr (coprime_mod_left _ _) rfl rfl, if_congr (coprime_mod_left _ _) rfl rfl]
  simp only [Nat.coprime_iff_gcd_eq_one, hGcd]

private theorem primorialApprox_natAbs_sub (w p q : ℕ) (hw : 3 ≤ w) :
    primorialApprox w ((p : ℤ) - q).natAbs =
      primorialApprox w (complementResidue (primorial w) (p % primorial w) (q % primorial w)) := by
  let M := primorial w
  have hM : 0 < M := primorial_pos w
  let a := p % M
  let b := q % M
  let d := complementResidue M a b
  let c := ((p : ℤ) - q).natAbs
  have ha : a < M := Nat.mod_lt _ hM
  have hb : b < M := Nat.mod_lt _ hM
  have hba : b + d ≡ a [MOD M] := by
    change (b + d) % M = a % M
    rw [Nat.mod_eq_of_lt ha]
    exact complementResidue_sum hM ha hb
  have hqp : q + d ≡ p [MOD M] :=
    (((Nat.mod_modEq q M).symm.add_right d).trans hba).trans (Nat.mod_modEq p M)
  have hdiv (r : ℕ) (hr : r ∣ M) : r ∣ c ↔ r ∣ d := by
    have h := hqp.of_dvd hr
    have hc : r ∣ c ↔ q ≡ p [MOD r] := by
      dsimp only [c]
      rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    rw [hc, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun hh => Nat.ModEq.add_left_cancel' q
      (show q + d ≡ q + 0 [MOD r] by simpa only [add_zero] using h.trans hh.symm),
      fun hh => (show q + d ≡ q [MOD r] by simpa only [add_zero] using hh.add_left q).symm.trans h⟩
  have hMprime (r : ℕ) (hp : r.Prime) (hr : r < w) : r ∣ M :=
    dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hr, hp⟩)
  have h2 : Even c ↔ Even d := by
    rw [even_iff_two_dvd, even_iff_two_dvd]
    exact hdiv 2 (hMprime 2 Nat.prime_two (by omega))
  change primorialApprox w c = primorialApprox w d
  by_cases hc : Even c
  · rw [primorialApprox_eq_localProd hw hc, primorialApprox_eq_localProd hw (h2.mp hc)]
    congr 1
    apply prod_congr rfl
    intro r hr
    obtain ⟨hrw, hp, _⟩ := mem_filter.mp hr
    simp only [primorialLocalFactor, hdiv r (hMprime r hp (mem_range.mp hrw))]
  · rw [primorialApprox_eq_zero_of_odd hw (Nat.not_even_iff_odd.mp hc),
      primorialApprox_eq_zero_of_odd hw (Nat.not_even_iff_odd.mp (fun hd => hc (h2.mpr hd)))]

private theorem sum_reducedClassMass_gapProfile (w : ℕ) (hw : 3 ≤ w) :
    (∑ b ∈ range (primorial w), ∑ c ∈ range (primorial w),
      reducedClassMass (primorial w) b * reducedClassMass (primorial w) c *
        primorialApprox w (complementResidue (primorial w) b c)) = goldbachPartial w := by
  let M := primorial w
  let r := reducedClassMass M
  let F := primorialApprox w
  have hM : 0 < M := primorial_pos w
  have hreindex (b : ℕ) (hb : b < M) :
      (∑ c ∈ range M, r b * r c * F (complementResidue M b c)) =
        ∑ a ∈ range M, r b * r (complementResidue M b a) * F a := by
    apply sum_nbij' (complementResidue M b) (complementResidue M b)
    · intro c _; exact mem_range.mpr (complementResidue_lt hM b c)
    · intro a _; exact mem_range.mpr (complementResidue_lt hM b a)
    · intro c hc; exact complementResidue_involutive hM hb (mem_range.mp hc)
    · intro c hc; exact complementResidue_involutive hM hb (mem_range.mp hc)
    · intro c hc; rw [complementResidue_involutive hM hb (mem_range.mp hc)]
  have hconv (a : ℕ) (ha : a < M) :
      (∑ b ∈ range M, r b * r (complementResidue M b a)) = F a / (M : ℝ) := by
    calc
      _ = ∑ b ∈ range M, r b * r (complementResidue M a b) := by
        apply sum_congr rfl; intro b hb
        rw [show r (complementResidue M b a) = r (complementResidue M a b) from
          reducedClassMass_complement_symm (mem_range.mp hb) ha]
      _ = _ := convolution_reducedClassMass w a
  change (∑ b ∈ range M, ∑ c ∈ range M, r b * r c * F (complementResidue M b c)) = _
  calc
    _ = ∑ b ∈ range M, ∑ a ∈ range M, r b * r (complementResidue M b a) * F a :=
      sum_congr rfl (fun b hb => hreindex b (mem_range.mp hb))
    _ = ∑ a ∈ range M, (F a / (M : ℝ)) * F a := by
      rw [sum_comm]; apply sum_congr rfl; intro a ha
      rw [← sum_mul, hconv a (mem_range.mp ha)]
    _ = (1 / (M : ℝ)) * ∑ a ∈ range M, (F a) ^ 2 := by
      rw [mul_sum]; apply sum_congr rfl; intro a _; ring
    _ = _ := by
      rw [← period_meanSq_primorialApprox hw]
      change (1 / (M : ℝ)) * (∑ a ∈ range M, (F a) ^ 2) =
        (1 / (M : ℝ)) * ∑ a ∈ (range M).filter Even, (F a) ^ 2
      congr 1; symm; apply sum_subset (filter_subset _ _)
      intro a ha hnot
      have ho := Nat.not_even_iff_odd.mp (fun hev => hnot (mem_filter.mpr ⟨ha, hev⟩))
      simp [F, primorialApprox_eq_zero_of_odd hw ho]

private theorem sum_oddPrimesUpTo_mod (M h : ℕ) (hM : 0 < M) (f : ℕ → ℝ) :
    (∑ p ∈ oddPrimesUpTo h, f (p % M)) =
      ∑ b ∈ range M, ((smallPrimeResidue h M b).card : ℝ) * f b := by
  have hmap : ∀ p ∈ oddPrimesUpTo h, p % M ∈ range M :=
    fun p _ => mem_range.mpr (Nat.mod_lt _ hM)
  rw [← sum_fiberwise_of_maps_to hmap (fun p => f (p % M))]
  apply sum_congr rfl; intro b _
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl; intro p hp
  rw [(mem_filter.mp hp).2]

private theorem allPairMean_primorialApprox_eq (w h : ℕ) (hw : 3 ≤ w)
    (hK : 0 < (oddPrimesUpTo h).card) :
    (1 / ((oddPrimesUpTo h).card : ℝ) ^ 2) *
      (∑ p ∈ oddPrimesUpTo h, ∑ q ∈ oddPrimesUpTo h, primorialApprox w ((p : ℤ) - q).natAbs) =
      ∑ b ∈ range (primorial w), ∑ c ∈ range (primorial w),
        (((smallPrimeResidue h (primorial w) b).card : ℝ) / ((oddPrimesUpTo h).card : ℝ)) *
        (((smallPrimeResidue h (primorial w) c).card : ℝ) / ((oddPrimesUpTo h).card : ℝ)) *
          primorialApprox w (complementResidue (primorial w) b c) := by
  let M := primorial w
  have hM : 0 < M := primorial_pos w
  let K : ℝ := (oddPrimesUpTo h).card
  have hK' : 0 < K := Nat.cast_pos.mpr hK
  let A := fun b : ℕ => ((smallPrimeResidue h M b).card : ℝ)
  let F := fun b c : ℕ => primorialApprox w (complementResidue M b c)
  have hfold :
      (∑ p ∈ oddPrimesUpTo h, ∑ q ∈ oddPrimesUpTo h, F (p % M) (q % M)) =
        ∑ b ∈ range M, A b * ∑ c ∈ range M, A c * F b c := by
    rw [sum_oddPrimesUpTo_mod M h hM (fun b => ∑ q ∈ oddPrimesUpTo h, F b (q % M))]
    apply sum_congr rfl; intro b _
    rw [sum_oddPrimesUpTo_mod M h hM (F b)]
  simp_rw [primorialApprox_natAbs_sub w _ _ hw]
  change (1 / K ^ 2) * (∑ p ∈ oddPrimesUpTo h, ∑ q ∈ oddPrimesUpTo h, F (p % M) (q % M)) =
    ∑ b ∈ range M, ∑ c ∈ range M, (A b / K) * (A c / K) * F b c
  rw [hfold, mul_sum]
  apply sum_congr rfl; intro b _
  rw [← mul_assoc, mul_sum]
  apply sum_congr rfl; intro c _
  field_simp

private theorem distinctSmallPrimeGapMean_add_diagonal (h : ℕ) (F : ℕ → ℝ)
    (hh : 0 < (oddPrimesUpTo h).card) :
    distinctSmallPrimeGapMean h F + F 0 / ((oddPrimesUpTo h).card : ℝ) =
      (1 / ((oddPrimesUpTo h).card : ℝ) ^ 2) *
        ∑ p ∈ oddPrimesUpTo h, ∑ q ∈ oddPrimesUpTo h, F ((p : ℤ) - q).natAbs := by
  classical
  let P := oddPrimesUpTo h
  let K : ℝ := P.card
  have hK : K ≠ 0 := (Nat.cast_pos.mpr hh).ne'
  let off := fun p q : ℕ => if p = q then (0 : ℝ) else F ((p : ℤ) - q).natAbs
  have hsplit :
      (∑ p ∈ P, ∑ q ∈ P, F ((p : ℤ) - q).natAbs) =
        (∑ p ∈ P, ∑ q ∈ P, off p q) + K * F 0 := by
    have hpoint (p q : ℕ) : F ((p : ℤ) - q).natAbs = off p q + (if q = p then F 0 else 0) := by
      by_cases hpq : p = q
      · subst q; simp [off]
      · simp [off, hpq, Ne.symm hpq]
    calc
      _ = ∑ p ∈ P, ((∑ q ∈ P, off p q) + F 0) := by
        apply sum_congr rfl; intro p hp
        have hqsum : (∑ q ∈ P, F ((p : ℤ) - q).natAbs) =
            ∑ q ∈ P, (off p q + if q = p then F 0 else 0) := sum_congr rfl (fun q _ => hpoint p q)
        rw [hqsum, sum_add_distrib, sum_ite_eq', ite_eq_left hp]
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  unfold distinctSmallPrimeGapMean
  change (1 / K ^ 2) * (∑ p ∈ P, ∑ q ∈ P, off p q) + F 0 / K =
    (1 / K ^ 2) * ∑ p ∈ P, ∑ q ∈ P, F ((p : ℤ) - q).natAbs
  rw [hsplit]; field_simp

private theorem distinctSmallPrimeGapMean_primorialApprox_tendsto_of_freq (h : ℝ → ℕ)
    (hh : Tendsto h atTop atTop)
    (hμ : Tendsto (fun X : ℝ => ((oddPrimesUpTo (h X)).card : ℝ) / Real.log X) atTop atTop)
    (hclass : SmallPrimeResidueFrequencies h) (w : ℕ) (hw : 3 ≤ w) :
    Tendsto (fun X : ℝ => distinctSmallPrimeGapMean (h X) (primorialApprox w))
      atTop (𝓝 (goldbachPartial w)) := by
  let M := primorial w
  let K := fun X : ℝ => ((oddPrimesUpTo (h X)).card : ℝ)
  let A := fun X : ℝ => fun b : ℕ => ((smallPrimeResidue (h X) M b).card : ℝ) / K X
  let F := primorialApprox w
  let G := fun b c => F (complementResidue M b c)
  let S := fun X : ℝ => ∑ b ∈ range M, ∑ c ∈ range M, A X b * A X c * G b c
  have hS : Tendsto S atTop (𝓝 (goldbachPartial w)) := by
    have ht := tendsto_finsetSum (range M) fun b hb => tendsto_finsetSum (range M) fun c hc =>
      ((hclass w hw b hb).mul (hclass w hw c hc)).mul_const (G b c)
    simpa only [M, G, F, sum_reducedClassMass_gapProfile w hw] using ht
  have hpos : ∀ᶠ X : ℝ in atTop, 0 < (oddPrimesUpTo (h X)).card := by
    filter_upwards [hh.eventually_ge_atTop 3] with X hx
    exact card_pos.mpr ⟨3, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hx⟩, Nat.prime_three⟩⟩
  have hfull : Tendsto (fun X : ℝ => (1 / (K X) ^ 2) *
      ∑ p ∈ oddPrimesUpTo (h X), ∑ q ∈ oddPrimesUpTo (h X), F ((p : ℤ) - q).natAbs)
      atTop (𝓝 (goldbachPartial w)) := by
    refine hS.congr' ?_
    filter_upwards [hpos] with X hp
    exact (allPairMean_primorialApprox_eq w (h X) hw hp).symm
  have hK : Tendsto K atTop atTop := by
    refine (hμ.atTop_mul_atTop₀ Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    change K X / Real.log X * Real.log X = K X
    exact div_mul_cancel₀ _ (Real.log_pos hX).ne'
  have hdiag : Tendsto (fun X : ℝ => F 0 / K X) atTop (𝓝 0) := by
    have hinv := hK.inv_tendsto_atTop.const_mul (F 0)
    simp only [mul_zero] at hinv
    refine hinv.congr fun X => ?_
    change F 0 * (K X)⁻¹ = F 0 / K X
    rw [div_eq_mul_inv]
  have ht := hfull.sub hdiag
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hpos] with X hp
  have heq := distinctSmallPrimeGapMean_add_diagonal (h X) F hp
  change (1 / (K X) ^ 2) *
    (∑ p ∈ oddPrimesUpTo (h X), ∑ q ∈ oddPrimesUpTo (h X), F ((p : ℤ) - q).natAbs) -
    F 0 / K X = distinctSmallPrimeGapMean (h X) F
  rw [← heq, add_sub_cancel_right]

private theorem distinctSmallPrimeGapMean_singularSeries_tendsto_of_freq (h : ℝ → ℕ)
    (hh : Tendsto h atTop atTop)
    (hμ : Tendsto (fun X : ℝ => ((oddPrimesUpTo (h X)).card : ℝ) / Real.log X) atTop atTop)
    (hclass : SmallPrimeResidueFrequencies h) :
    Tendsto (fun X : ℝ => distinctSmallPrimeGapMean (h X) singularSeries)
      atTop (𝓝 goldbachConst) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨w₀, hw₀, htrunc⟩ := distinctSmallPrimeGapMean_approx_small hthird
  obtain ⟨w₁, hw₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp tendsto_goldbachPartial)
    (ε / 3) hthird)
  let w := max w₀ w₁
  have hw : 3 ≤ w := hw₀.trans (le_max_left _ _)
  have hC := hw₁ w (le_max_right _ _)
  have hfixed := distinctSmallPrimeGapMean_primorialApprox_tendsto_of_freq h hh hμ hclass w hw
  filter_upwards [hh.eventually (htrunc w (le_max_left _ _)),
    (Metric.tendsto_nhds.mp hfixed) (ε / 3) hthird] with X ht hf
  rw [Real.dist_eq] at hC hf ⊢
  rw [abs_sub_comm] at ht
  refine (abs_sub_le _ (distinctSmallPrimeGapMean (h X) (primorialApprox w)) _).trans_lt ?_
  linarith [abs_sub_le (distinctSmallPrimeGapMean (h X) (primorialApprox w))
    (goldbachPartial w) goldbachConst]

/-! ## Part 2: Squared-divisor majorant extended to ALL `0 < θ ≤ 1` (`a = θ/4`) -/

private theorem eventually_logSq_add_rpow_lt {σ : ℝ} (hσ : σ < 1) :
    ∀ᶠ X : ℝ in atTop, (Real.log X) ^ 2 + X ^ σ < X := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have hpow : Tendsto (fun X : ℝ => X ^ σ / X) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (show 0 < 1 - σ by linarith)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [neg_sub, Real.rpow_sub hX, Real.rpow_one]
  have hSum : Tendsto (fun X : ℝ => ((Real.log X) ^ 2 + X ^ σ) / X) atTop (𝓝 0) := by
    simpa [add_div, Real.rpow_natCast] using hlog.add hpow
  filter_upwards [hSum.eventually (eventually_lt_nhds zero_lt_one),
    eventually_gt_atTop (0 : ℝ)] with X h hX
  simpa using (div_lt_iff₀ hX).mp h

private theorem logarithmicSquaredDivisorWeight_primeMajorant (χ : ℝ → ℝ) (hχ : χ 0 = 1)
    {θ c σ : ℝ} (hcχ : 0 < squaredCutoffEnergy χ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (hc : c ≤ σ / squaredCutoffEnergy χ) (h : ℝ → ℕ)
    (hlarge : ∀ᶠ X : ℝ in atTop, 3 ≤ h X)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X) ^ 2) :
    PrescribedBlockPrimeMajorant θ c h
      (logarithmicSquaredDivisorWeight χ (squaredCutoffEnergy χ) σ) := by
  filter_upwards [hlarge, hcap, eventually_logSq_add_rpow_lt hσ₁, eventually_ge_atTop (1 : ℝ)]
    with X hlarge hcap hx hX
  have hR : 0 ≤ X ^ σ := Real.rpow_nonneg (by linarith) _
  have hShort : X ^ σ < X - (h X : ℝ) := by linarith
  refine ⟨hlarge, by linarith, logarithmicSquaredDivisorWeight_nonneg χ hcχ hσ₀ hX, ?_⟩
  intro q hq
  obtain ⟨hBlock, hprime⟩ := mem_filter.mp hq
  have hlo := (mem_Ioc.mp hBlock).1
  have hq' : X - (h X : ℝ) < q := (Nat.floor_lt (by linarith)).mp hlo
  rw [logarithmicSquaredDivisorWeight_at_prime χ hχ hσ₀ hX hprime (hShort.trans hq')]
  exact mul_le_mul_of_nonneg_right hc (Real.log_nonneg hX)

/-- For every `0 < θ ≤ 1`, the squared-divisor majorant provides all interior
coefficients below `θ/4` using GRH small-prime residue frequencies. -/
theorem prescribedBlockMajorantsBelow_quarter_grh (hg : PrimeShifts.DirichletGRH)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (h : ℝ → ℕ)
    (hlarge : Tendsto (fun X : ℝ => (h X : ℝ) / (Real.log X * Real.log (Real.log X))) atTop atTop)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X) ^ 2) :
    PrescribedBlockMajorantsBelow θ (θ / 4) h := by
  have hμ := oddPrimeCount_tendsto_atTop_of_supercriticalCutoff h hlarge
  have hh := cutoff_tendsto_atTop_of_supercritical h hμ
  have hsmall := smallPrimeResidueFrequencies_grh hg hh
  have hgap := distinctSmallPrimeGapMean_singularSeries_tendsto_of_freq h hh hμ hsmall
  intro c hc hca
  obtain ⟨σ, hcσ, hσ⟩ := exists_between hca
  have hσ₀ := hc.trans hcσ
  have hσ₁ : σ < 1 := by linarith
  have hσθ : 4 * σ < θ := by linarith
  let ε := (σ - c) / (2 * c)
  have hε : 0 < ε := div_pos (sub_pos.mpr hcσ) (by positivity)
  obtain ⟨χ, hχ, hχ₀, hSupp, hχB, hχc, hχc₁⟩ := exists_squaredDivisorCutoff ε hε
  have hχB' (x : ℝ) : |χ x| ≤ 1 := by
    simpa only [abs_of_nonneg (hχB x).1] using (hχB x).2
  have hcχ : c ≤ σ / squaredCutoffEnergy χ := by
    apply (le_div_iff₀ hχc).mpr
    have h₁ := mul_le_mul_of_nonneg_left hχc₁.le hc.le
    have h₂ : c * (1 + ε) = (c + σ) / 2 := by dsimp [ε]; field_simp [hc.ne'] <;> ring
    rw [h₂] at h₁
    linarith
  have hlog : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ X := by
    filter_upwards [hcap, eventually_logSq_add_rpow_lt hσ₁, eventually_ge_atTop (1 : ℝ)]
      with X hcap hx hX
    linarith [Real.rpow_nonneg (show 0 ≤ X by linarith) σ]
  let ν := logarithmicSquaredDivisorWeight χ (squaredCutoffEnergy χ) σ
  have hmaj : PrescribedBlockPrimeMajorant θ c h ν :=
    logarithmicSquaredDivisorWeight_primeMajorant χ hχ₀ hχc hσ₀.le hσ₁ hcχ h
      (hh.eventually_ge_atTop 3) hcap
  have hshiftClass : ShiftedWeightPrimeClassMeans θ h ν := by
    intro w hw ε' hε'
    have hClasses := logarithmicSquaredDivisorWeight_class_means χ hχ hSupp hχB' hχc hσ₀ hσθ
      w (by omega) ε' hε'
    filter_upwards [hClasses, hlog] with X hClasses hlog p hp b hb
    have hp' := (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2 : (p : ℝ) ≤ h X).trans hlog
    exact hClasses (X - p) (sub_nonneg.mpr hp') b hb
  have hoff : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ X : ℝ in atTop,
      ∀ p ∈ oddPrimesUpTo (h X), ∀ q ∈ oddPrimesUpTo (h X), p ≠ q →
      fullShiftedWeightCorrelation X (X ^ θ) (ν X) p q -
        singularSeries ((p : ℤ) - q).natAbs ≤ ε' := by
    intro ε' hε'
    filter_upwards [logarithmicSquaredDivisorWeight_fullPair_offDiagonal χ hχ hSupp hχB' hχc
      hσ₀ hσθ h hcap ε' hε', hlog] with X hPair hlog p hp q hq hpq
    exact (le_abs_self _).trans (hPair X hlog p hp q hq hpq)
  have hdiag : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℝ in atTop,
      ∀ p ∈ oddPrimesUpTo (h X), fullShiftedWeightCorrelation X (X ^ θ) (ν X) p p ≤ B * Real.log X := by
    obtain ⟨C, hC, hDiag⟩ := logarithmicSquaredDivisorWeight_fullPair_diagonal χ hχ hSupp hχB' hχc
      hσ₀ hσθ h hcap
    refine ⟨C, hC, ?_⟩
    filter_upwards [hDiag, hlog] with X hDiag hlog p hp
    exact hDiag X hlog p hp
  have hclass := prescribedBlockClassMeans_of_shiftedWeightPrimeClassMeans hθ₀ h ν
    (hmaj.mono (fun _ hx => hx.1)) (hmaj.mono (fun _ hx => hx.2.1)) hsmall hshiftClass
  exact ⟨ν, hmaj, hclass,
    tendsto_blockL2Sq_meanShiftedWeight_of_fullCorrelations hθ₀ h ν hμ
      (hmaj.mono (fun _ hx => hx.2.2.1)) hclass hoff hdiag hgap⟩

/-- **Theorem 2 (Elementary `θ/4` branch across ALL `1/2 < θ ≤ 1`) under Dirichlet GRH.**
For every `1/2 < θ ≤ 1`, every supercritical cutoff `h/(L log L) → ∞` with `h ≤ L^2`,
and every nonnegative threshold `t(X) = o(K_h / L)`, at least a `θ/4`-fraction of
even endpoints exceed `t(X)` representations, and `limsup M(X; h) ≤ 4 C / θ`. -/
theorem logarithmicCutoff_quarter_bounds_grh (hg : PrimeShifts.DirichletGRH)
    {θ : ℝ} (hθ : 1 / 2 < θ) (hθle : θ ≤ 1)
    (h : ℝ → ℕ) (t : ℝ → ℝ)
    (hlarge : Tendsto (fun X : ℝ => (h X : ℝ) / (Real.log X * Real.log (Real.log X))) atTop atTop)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X) ^ 2)
    (ht : ∀ᶠ X : ℝ in atTop, 0 ≤ t X)
    (htSmall : Tendsto (fun X : ℝ => t X /
      (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0)) :
    θ / 4 ≤ liminf (fun X : ℝ =>
      let E := evenBlock X (X ^ θ)
      ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ))
      atTop ∧
    limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop ≤
      4 * goldbachConst / θ := by
  have hθpos : 0 < θ := by linarith
  have hμ := oddPrimeCount_tendsto_atTop_of_supercriticalCutoff h hlarge
  have hh := cutoff_tendsto_atTop_of_supercritical h hμ
  have hgProj := smallGoldbachCountProjections_grh hg hθ hθle hh hcap
  have hweights := prescribedBlockMajorantsBelow_quarter_grh hg hθpos hθle h hlarge hcap
  let a : ℝ := θ / 4
  have ha : 0 < a := by positivity
  let fraction := fun X : ℝ =>
    let E := evenBlock X (X ^ θ)
    ((E.filter (fun N => t X < (smallGoldbachCount (h X) N : ℝ))).card : ℝ) / (E.card : ℝ)
  let L := liminf fraction atTop
  let B := limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop
  have hinner (c : ℝ) (hc : 0 < c) (hca : c < a) : c ≤ L ∧ B ≤ goldbachConst / c := by
    obtain ⟨ν, hmajorant, hUClass, hUSecond⟩ := hweights c hc hca
    exact ⟨normalizedSmallGoldbach_liminf_threshold_ge_of_projection hθpos hc h ν t
        hmajorant (fun w hw hF => (hgProj w hw).2 hF) hUClass hUSecond ht htSmall,
      goldbachPairMoment_limsup_le_of_majorant_and_projection hθpos hc h ν
        hmajorant (fun w hw => (hgProj w hw).1) hUClass hUSecond hcap⟩
  have hEq : 4 * goldbachConst / θ = goldbachConst / a := by dsimp [a]; field_simp
  rw [hEq]
  change a ≤ L ∧ B ≤ goldbachConst / a
  constructor
  · by_contra! hL
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt ha hL)
    have hcb := (hinner c ((le_max_left _ _).trans_lt hc) hca).1
    exact (not_lt_of_ge hcb) ((le_max_right _ _).trans_lt hc)
  · by_contra! hB
    have hBpos : 0 < B := (div_pos goldbachConst_pos ha).trans hB
    have hratio : goldbachConst / B < a :=
      (div_lt_iff₀ hBpos).2 (by simpa only [mul_comm] using (div_lt_iff₀ ha).mp hB)
    obtain ⟨c, hc, hca⟩ := exists_between hratio
    have hcpos := (div_pos goldbachConst_pos hBpos).trans hc
    have hstrict : goldbachConst / c < B :=
      (div_lt_iff₀ hcpos).2 (by simpa only [mul_comm] using (div_lt_iff₀ hBpos).mp hc)
    exact (not_lt_of_ge (hinner c hcpos hca).2) hstrict

/-! ## Part 3: Proposition C.1 (Density-One Criterion at Logarithmic Cutoffs `1/2 < θ ≤ 1`) -/

private theorem blockPrimePairCount_enlarged_le (X Y : ℝ) (h d : ℕ) (hX : (h : ℝ) ≤ X) :
    blockPrimePairCount (X - (h : ℝ)) (Y + (h : ℝ)) d ≤ blockPrimePairCount X Y d + h := by
  let A := (intBlock (X - (h : ℝ)) (Y + (h : ℝ))).filter fun q => Nat.Prime q ∧ Nat.Prime (q + d)
  let B := (intBlock X Y).filter fun q => Nat.Prime q ∧ Nat.Prime (q + d)
  have hshift : ⌊X - (h : ℝ)⌋₊ + h = ⌊X⌋₊ := by
    rw [← Nat.floor_add_natCast (sub_nonneg.mpr hX)]; congr 1; ring
  have hupper : X - (h : ℝ) + (Y + (h : ℝ)) = X + Y := by ring
  have hsub : B ⊆ A := by
    intro q hq
    obtain ⟨hI, hp⟩ := mem_filter.mp hq
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by rw [hupper]; exact hu⟩, hp⟩
  have hdiff : A \ B ⊆ Ioc ⌊X - (h : ℝ)⌋₊ (⌊X - (h : ℝ)⌋₊ + h) := by
    intro q hq
    obtain ⟨hqA, hqB⟩ := mem_sdiff.mp hq
    obtain ⟨hI, hp⟩ := mem_filter.mp hqA
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hI
    rw [hupper] at hu
    refine mem_Ioc.mpr ⟨hl, ?_⟩
    by_contra hgt
    push Not at hgt
    exact hqB (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hu⟩, hp⟩)
  have hcard : (A \ B).card ≤ h :=
    (card_le_card hdiff).trans_eq (by rw [Nat.card_Ioc, Nat.add_sub_cancel_left])
  have he := card_sdiff_add_card_inter A B
  rw [inter_eq_right.mpr hsub] at he
  change A.card ≤ B.card + h
  omega

private theorem sum_smallPrimePairCount_le_sq (h : ℕ) :
    (∑ d ∈ Icc 1 h, smallPrimePairCount h d) ≤ (oddPrimesUpTo h).card ^ 2 := by
  let P := oddPrimesUpTo h
  let S := (Icc 1 h).sigma fun d => P.filter fun p => p + d ∈ P
  have hinj : S.card ≤ (P ×ˢ P).card := by
    apply card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ => (x.2, x.2 + x.1))
    · rintro ⟨d, p⟩ hx
      obtain ⟨_, hp⟩ := mem_sigma.mp hx
      obtain ⟨hpP, hpdP⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨hpP, hpdP⟩
    · rintro ⟨d₁, p₁⟩ _ ⟨d₂, p₂⟩ _ heq
      have hp : p₁ = p₂ := congrArg Prod.fst heq
      have hpd : p₁ + d₁ = p₂ + d₂ := congrArg Prod.snd heq
      have hd : d₁ = d₂ := by omega
      subst hp; subst hd; rfl
  rw [card_sigma, card_product, ← pow_two] at hinj
  exact hinj

private theorem countMoment_le_goldbachPairMoment_add_err (X Y : ℝ) (h : ℕ)
    (hX : (h : ℝ) + 4 < X) (hY : 0 < Y) (hh : 3 ≤ h) :
    blockL2Sq X Y (normalizedSmallGoldbachCount X h) ≤
      goldbachPairMoment X Y h +
        ((Real.log X) ^ 2 / (Y * ((oddPrimesUpTo h).card : ℝ))) *
          ((PrimeShifts.primesInBlock (X - (h : ℝ)) (Y + (h : ℝ))).card : ℝ) +
        2 * (h : ℝ) * (Real.log X) ^ 2 / Y := by
  let K : ℝ := (oddPrimesUpTo h).card
  let L := Real.log X
  let scale := L ^ 2 / (Y * K ^ 2)
  have hK : 0 < K := Nat.cast_pos.mpr (card_pos.mpr ⟨3, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, hh⟩, Nat.prime_three⟩⟩)
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hnorm : blockL2Sq X Y (normalizedSmallGoldbachCount X h) =
      scale * (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ) ^ 2) := by
    simp only [blockL2Sq, normalizedSmallGoldbachCount, mul_pow, ← mul_sum]
    change (1 / Y) * ((L / K) ^ 2 * ∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ) ^ 2) =
      scale * _
    dsimp [scale]; field_simp [hY.ne', hK.ne']
  have hdiag : ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N : ℕ) : ℝ) ≤
      K * ((PrimeShifts.primesInBlock (X - (h : ℝ)) (Y + (h : ℝ))).card : ℝ) := by
    dsimp only [K]
    exact_mod_cast sum_smallGoldbachCount_le_primeCount X Y h (by linarith)
  have hoff1 : ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N * (smallGoldbachCount h N - 1) : ℕ) : ℝ) ≤
      2 * ∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) *
        (blockPrimePairCount (X - (h : ℝ)) (Y + (h : ℝ)) d : ℝ) := by
    exact_mod_cast factorialMoment_le_enlargedPairSum X Y h hX
  have hoff2 : (∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) *
      (blockPrimePairCount (X - (h : ℝ)) (Y + (h : ℝ)) d : ℝ)) ≤
      (∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) * (blockPrimePairCount X Y d : ℝ)) +
        K ^ 2 * (h : ℝ) := by
    calc
      _ ≤ ∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) *
          ((blockPrimePairCount X Y d : ℝ) + (h : ℝ)) := by
        apply sum_le_sum; intro d _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact_mod_cast blockPrimePairCount_enlarged_le X Y h d (by linarith)
      _ = (∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) * (blockPrimePairCount X Y d : ℝ)) +
          (∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ)) * (h : ℝ) := by
        simp_rw [mul_add, sum_add_distrib, sum_mul]
      _ ≤ _ := by
        gcongr
        dsimp only [K]
        exact_mod_cast sum_smallPrimePairCount_le_sq h
  have hpoint (r : ℕ) : r ^ 2 = r + r * (r - 1) := by
    cases r with
    | zero => simp
    | succ r => simp [pow_two, Nat.mul_succ, Nat.add_comm]
  have hsplit : (∑ N ∈ evenBlock X Y, (smallGoldbachCount h N : ℝ) ^ 2) =
      ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N : ℕ) : ℝ) +
        ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N * (smallGoldbachCount h N - 1) : ℕ) : ℝ) := by
    have hnat : (∑ N ∈ evenBlock X Y, smallGoldbachCount h N ^ 2) =
        (∑ N ∈ evenBlock X Y, smallGoldbachCount h N) +
          (∑ N ∈ evenBlock X Y, smallGoldbachCount h N * (smallGoldbachCount h N - 1)) := by
      simp_rw [hpoint, sum_add_distrib]
    exact_mod_cast hnat
  rw [hnorm, hsplit]
  have hsum_le :
      ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N : ℕ) : ℝ) +
        ((∑ N ∈ evenBlock X Y, smallGoldbachCount h N * (smallGoldbachCount h N - 1) : ℕ) : ℝ) ≤
      2 * (∑ d ∈ Icc 1 h, (smallPrimePairCount h d : ℝ) * (blockPrimePairCount X Y d : ℝ)) +
        K * ((PrimeShifts.primesInBlock (X - (h : ℝ)) (Y + (h : ℝ))).card : ℝ) +
        2 * K ^ 2 * (h : ℝ) := by linarith
  refine (mul_le_mul_of_nonneg_left hsum_le hscale).trans_eq ?_
  unfold goldbachPairMoment
  change scale * _ = (2 * L ^ 2 / (Y * K ^ 2)) * _ + (L ^ 2 / (Y * K)) * _ + 2 * (h : ℝ) * L ^ 2 / Y
  dsimp [scale]
  field_simp [hY.ne', hK.ne']

private theorem tendsto_countMoment_sub_pairMoment_zero
    {θ : ℝ} (hθ : 0 < θ) (h : ℝ → ℕ)
    (hlarge : Tendsto (fun X : ℝ => (h X : ℝ) / (Real.log X * Real.log (Real.log X))) atTop atTop)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X) ^ 2) :
    Tendsto (fun X : ℝ =>
      blockL2Sq X (X ^ θ) (normalizedSmallGoldbachCount X (h X)) -
        goldbachPairMoment X (X ^ θ) (h X)) atTop (𝓝 0) := by
  have hμ := oddPrimeCount_tendsto_atTop_of_supercriticalCutoff h hlarge
  have hh := cutoff_tendsto_atTop_of_supercritical h hμ
  obtain ⟨Tp, Cp, hTp, hCp, hprimes⟩ := primeCount_realBlock_le
  have herr_tail : Tendsto (fun X : ℝ => (Real.log X) ^ 4 / X ^ θ) atTop (𝓝 0) := by
    refine ((isLittleO_log_rpow_rpow_atTop (s := θ) 4 hθ).tendsto_div_nhds_zero).congr fun X => ?_
    exact congrArg (fun z : ℝ => z / X ^ θ) (Real.rpow_natCast _ 4)
  have herr_diag : Tendsto (fun X : ℝ => (4 * Cp / θ) *
      (Real.log X / ((oddPrimesUpTo (h X)).card : ℝ))) atTop (𝓝 0) := by
    have hinv := hμ.inv_tendsto_atTop.const_mul (4 * Cp / θ)
    rw [mul_zero] at hinv
    refine hinv.congr fun X => ?_
    change (4 * Cp / θ) * (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)⁻¹ = _
    rw [inv_div]
  have hlow : Tendsto (fun X : ℝ => -((Real.log X) ^ 4 / X ^ θ)) atTop (𝓝 0) := by
    simpa using herr_tail.neg
  have hhigh : Tendsto (fun X : ℝ => (4 * Cp / θ) *
      (Real.log X / ((oddPrimesUpTo (h X)).card : ℝ)) + 2 * ((Real.log X) ^ 4 / X ^ θ))
      atTop (𝓝 0) := by
    simpa using herr_diag.add (herr_tail.const_mul 2)
  have hsmallY := (isLittleO_log_rpow_rpow_atTop (s := θ) 2 hθ).tendsto_div_nhds_zero
  have hsmallX := (isLittleO_log_rpow_rpow_atTop (s := 1) 2 zero_lt_one).tendsto_div_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hcap, hh.eventually_ge_atTop 3, eventually_ge_atTop (2 : ℝ)] with X hcapX hh3 hX
    have hY : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) _
    have hcomp := goldbachPairMoment_le_countMoment_add_rightTail X (X ^ θ) (h X) hX hY hh3
    have hb : (h X : ℝ) * (Real.log X) ^ 2 / X ^ θ ≤ (Real.log X) ^ 4 / X ^ θ := by
      apply div_le_div_of_nonneg_right _ hY.le
      calc _ ≤ (Real.log X) ^ 2 * (Real.log X) ^ 2 := mul_le_mul_of_nonneg_right hcapX (sq_nonneg _)
        _ = _ := by ring
    linarith
  · filter_upwards [hcap, hh.eventually_ge_atTop 3, eventually_ge_atTop (10 : ℝ),
      (tendsto_rpow_atTop hθ).eventually_ge_atTop (max Tp 2),
      hsmallY.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      hsmallX.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with X hcapX hh3 hX hYlarge hYsm hXsm
    let Y := X ^ θ
    let K : ℝ := (oddPrimesUpTo (h X)).card
    have hXpos : 0 < X := by linarith
    have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
    have hKpos : 0 < K := Nat.cast_pos.mpr (card_pos.mpr ⟨3, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨le_rfl, hh3⟩, Nat.prime_three⟩⟩)
    have hhY : (h X : ℝ) ≤ Y := by
      have hp : Real.log X ^ (2 : ℝ) = Real.log X ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [hp] at hYsm
      exact hcapX.trans (((div_lt_iff₀ hYpos).mp hYsm).le.trans_eq (one_mul _))
    have hhX : (h X : ℝ) + 4 < X := by
      have hp : Real.log X ^ (2 : ℝ) = Real.log X ^ (2 : ℕ) := Real.rpow_natCast _ 2
      rw [hp, Real.rpow_one] at hXsm
      have := (div_lt_iff₀ hXpos).mp hXsm
      linarith
    have hZlower : Y ≤ Y + (h X : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hZupper : Y + (h X : ℝ) ≤ 2 * Y := by linarith
    have hZlog : θ * Real.log X ≤ Real.log (Y + (h X : ℝ)) := by
      have := Real.log_le_log hYpos hZlower
      rwa [show Real.log Y = θ * Real.log X from Real.log_rpow hXpos θ] at this
    have hcard := hprimes (X - (h X : ℝ)) (Y + (h X : ℝ)) (by linarith)
      ((le_max_left _ _).trans (hYlarge.trans hZlower))
    have hZlog_pos : 0 < Real.log (Y + (h X : ℝ)) := lt_of_lt_of_le (mul_pos hθ hLpos) hZlog
    have hZratio : (Y + (h X : ℝ)) / Real.log (Y + (h X : ℝ)) ≤ (2 / θ) * (Y / Real.log X) := by
      have h1 := (div_le_div_of_nonneg_right hZupper hZlog_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hθ hLpos) hZlog)
      refine h1.trans_eq ?_
      field_simp [hθ.ne', hLpos.ne']
    have hdiag_le :
        ((Real.log X) ^ 2 / (Y * K)) * ((PrimeShifts.primesInBlock (X - (h X : ℝ)) (Y + (h X : ℝ))).card : ℝ) ≤
          (4 * Cp / θ) * (Real.log X / K) := by
      calc
        _ ≤ ((Real.log X) ^ 2 / (Y * K)) * (Cp * ((2 / θ) * (Y / Real.log X))) := by
          gcongr; exact hcard.trans (mul_le_mul_of_nonneg_left hZratio hCp.le)
        _ = (2 * Cp / θ) * (Real.log X / K) := by field_simp [hYpos.ne', hKpos.ne', hLpos.ne', hθ.ne']
        _ ≤ _ := by
          have hnn : 0 ≤ (2 * Cp / θ) * (Real.log X / K) := by positivity
          have heq4 : (4 * Cp / θ) * (Real.log X / K) = 2 * ((2 * Cp / θ) * (Real.log X / K)) := by ring
          linarith
    have htail_le : 2 * (h X : ℝ) * (Real.log X) ^ 2 / Y ≤ 2 * ((Real.log X) ^ 4 / Y) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hYpos.le
      have : (h X : ℝ) * (Real.log X) ^ 2 ≤ (Real.log X) ^ 4 := by
        calc _ ≤ (Real.log X) ^ 2 * (Real.log X) ^ 2 := mul_le_mul_of_nonneg_right hcapX (sq_nonneg _)
          _ = _ := by ring
      linarith
    have hmain := countMoment_le_goldbachPairMoment_add_err X Y (h X) hhX hYpos hh3
    linarith

private theorem eventually_primorialApprox_ge_twinPrimeConst :
    ∀ᶠ w : ℕ in atTop, 3 ≤ w ∧ ∀ n : ℕ, Even n → twinPrimeConst ≤ primorialApprox w n := by
  have hpartial := tendsto_twinPrimePartial.eventually
    (Ioi_mem_nhds (show twinPrimeConst / 2 < twinPrimeConst by linarith [twinPrimeConst_pos]))
  filter_upwards [eventually_ge_atTop 3, hpartial] with w hw hp
  refine ⟨hw, fun n hn => ?_⟩
  have hprod : twinPrimePartial w ≤
      ∏ p ∈ (range w).filter (fun p => p.Prime ∧ 2 < p), primorialLocalFactor p n := by
    unfold twinPrimePartial
    apply prod_le_prod₀
    · intro p hmem
      have hpR : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hmem).2.2
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (sq_pos_of_pos (show 0 < (p : ℝ) - 1 by linarith))).2
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    · intro p hmem
      have hpR : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hmem).2.2
      unfold primorialLocalFactor
      split_ifs
      · exact (sub_le_self _ (by positivity)).trans
          ((le_div_iff₀ (show 0 < (p : ℝ) - 1 by linarith)).2 (by linarith))
      · exact le_rfl
  rw [primorialApprox_eq_localProd hw hn]
  linarith

private theorem tendsto_evenBlock_card_div_rpow {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun X : ℝ => ((evenBlock X (X ^ θ)).card : ℝ) / X ^ θ) atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd : Tendsto (fun X : ℝ => (4 : ℝ) / X ^ θ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hθ)
  filter_upwards [hd.eventually (Iio_mem_nhds hε), eventually_gt_atTop (0 : ℝ)] with X hbound hX
  let Y := X ^ θ
  have hY : 0 < Y := Real.rpow_pos_of_pos hX _
  have hn := sum_evenBlock_periodic (W := 2) (by decide) (by decide) (fun _ => (1 : ℝ))
    (by simp) (by simp) X Y hX.le hY.le
  have htwo : ((range 2).filter Even) = {0} := by decide
  have hsup : (range 2).sup' ⟨0, by decide⟩ (fun _ => (1 : ℝ)) = 1 := sup'_const _ _
  dsimp only at hn
  rw [hsup] at hn
  have he : |((evenBlock X Y).card : ℝ) - Y / 2| ≤ 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num]
    simpa [htwo, nsmul_eq_mul] using hn
  change dist (((evenBlock X Y).card : ℝ) / Y) (1 / 2) < ε
  rw [Real.dist_eq, show ((evenBlock X Y).card : ℝ) / Y - (1 / 2 : ℝ) =
    (((evenBlock X Y).card : ℝ) - Y / 2) / Y by field_simp [hY.ne'], abs_div, abs_of_pos hY]
  exact (div_le_div_of_nonneg_right he hY.le).trans_lt hbound

/-- **Proposition C.1 (Density-One Criterion at Logarithmic Cutoffs `1/2 < θ ≤ 1`).**
Under Dirichlet GRH, for every `1/2 < θ ≤ 1`, every supercritical cutoff
`h/(L log L) → ∞` with `h ≤ L^2`, and every threshold `0 ≤ t(X) = o(K_h / L)`,
the sharp pair-moment upper bound `limsup M(X; h) ≤ goldbachConst` forces:
1. `M(X; h) → goldbachConst`,
2. the fraction of even endpoints with `G(N; h) ≤ t(X)` tends to `0`, and
3. the exceptional fraction `exceptionalEvenCount / |evenBlock|` tends to `0`. -/
theorem logarithmicCutoff_density_one_criterion_grh (hg : PrimeShifts.DirichletGRH)
    {θ : ℝ} (hθ : 1 / 2 < θ) (hθle : θ ≤ 1)
    (h : ℝ → ℕ) (t : ℝ → ℝ)
    (hlarge : Tendsto (fun X : ℝ => (h X : ℝ) / (Real.log X * Real.log (Real.log X))) atTop atTop)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X) ^ 2)
    (ht : ∀ᶠ X : ℝ in atTop, 0 ≤ t X)
    (htSmall : Tendsto (fun X : ℝ => t X /
      (((oddPrimesUpTo (h X)).card : ℝ) / Real.log X)) atTop (𝓝 0))
    (hM_le : limsup (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop ≤ goldbachConst) :
    Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)) atTop (𝓝 goldbachConst) ∧
    Tendsto (fun X : ℝ =>
      let E := evenBlock X (X ^ θ)
      ((E.filter (fun N => (smallGoldbachCount (h X) N : ℝ) ≤ t X)).card : ℝ) / (E.card : ℝ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ =>
      (exceptionalEvenCount X (X ^ θ) (h X) : ℝ) / ((evenBlock X (X ^ θ)).card : ℝ))
      atTop (𝓝 0) := by
  have hθpos : 0 < θ := by linarith
  have hμ := oddPrimeCount_tendsto_atTop_of_supercriticalCutoff h hlarge
  have hh := cutoff_tendsto_atTop_of_supercritical h hμ
  have hgProj := smallGoldbachCountProjections_grh hg hθ hθle hh hcap
  have hdiff := tendsto_countMoment_sub_pairMoment_zero hθpos h hlarge hcap
  let M := fun X : ℝ => goldbachPairMoment X (X ^ θ) (h X)
  let G2 := fun X : ℝ => blockL2Sq X (X ^ θ) (normalizedSmallGoldbachCount X (h X))
  have hM_bdd : IsBoundedUnder (· ≤ ·) atTop M := by
    have hweights := prescribedBlockMajorantsBelow_quarter_grh hg hθpos hθle h hlarge hcap
    obtain ⟨ν, hmaj, hUClass, hUSecond⟩ := hweights (θ / 8) (by positivity) (by linarith)
    have hG2_ev := eventually_normalizedSmallGoldbach_secondMoment_le_of_projection
      hθpos (by positivity) h ν hmaj (fun w hw => (hgProj w hw).1) hUClass hUSecond 1 one_pos
    refine ⟨goldbachConst / (θ / 8) + 2, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hG2_ev, hdiff.eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)]
      with X hG2X hDX
    dsimp [M, G2] at hG2X hDX ⊢
    linarith [hDX.1]
  -- Step 1: `M → goldbachConst` and `G2 → goldbachConst`
  have hM_lim : Tendsto M atTop (𝓝 goldbachConst) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hM_upper : ∀ᶠ X : ℝ in atTop, M X < goldbachConst + ε :=
      eventually_lt_of_limsup_lt (hM_le.trans_lt (by linarith)) hM_bdd
    obtain ⟨w, hw, hwC⟩ := ((eventually_ge_atTop (3 : ℕ)).and
      (tendsto_goldbachPartial.eventually
        (Ioi_mem_nhds (show goldbachConst - ε / 3 < goldbachConst by linarith)))).exists
    have hmix := ((hgProj w hw).1).eventually
      (Ioi_mem_nhds (show goldbachPartial w - ε / 6 < goldbachPartial w by linarith))
    have hFw := (tendsto_blockL2Sq_primorialApprox hθpos hw).eventually
      (Iio_mem_nhds (show goldbachPartial w < goldbachPartial w + ε / 6 by linarith))
    have hdiff_ev := hdiff.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 6 by linarith))
    filter_upwards [hM_upper, hmix, hFw, hdiff_ev, eventually_gt_atTop (0 : ℝ)]
      with X hMu hMix hF hD hX
    have hY : 0 < X ^ θ := Real.rpow_pos_of_pos hX _
    have hnn : 0 ≤ blockL2Sq X (X ^ θ) (fun N =>
        normalizedSmallGoldbachCount X (h X) N - primorialApprox w N) := by
      unfold blockL2Sq; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    have hexp : blockL2Sq X (X ^ θ) (fun N =>
        normalizedSmallGoldbachCount X (h X) N - primorialApprox w N) =
        G2 X - 2 * ((1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ),
          normalizedSmallGoldbachCount X (h X) N * primorialApprox w N) +
        blockL2Sq X (X ^ θ) (primorialApprox w) := by
      dsimp only [G2]
      unfold blockL2Sq
      dsimp only
      have hsum : (∑ N ∈ evenBlock X (X ^ θ),
          (normalizedSmallGoldbachCount X (h X) N - primorialApprox w N) ^ 2) =
          (∑ N ∈ evenBlock X (X ^ θ), (normalizedSmallGoldbachCount X (h X) N) ^ 2) -
          2 * (∑ N ∈ evenBlock X (X ^ θ), normalizedSmallGoldbachCount X (h X) N * primorialApprox w N) +
          (∑ N ∈ evenBlock X (X ^ θ), (primorialApprox w N) ^ 2) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun N _ => by ring
      rw [hsum]; simp only [one_div]; ring
    have hM_low : goldbachConst - ε < M X := by
      dsimp [M, G2] at hD hexp ⊢
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hG2_lim : Tendsto G2 atTop (𝓝 goldbachConst) := by
    have h := hdiff.add hM_lim
    rw [zero_add] at h
    exact h.congr fun X => by dsimp [G2, M]; ring
  -- Step 2: Threshold miss fraction tends to `0`
  have hmiss_lim : Tendsto (fun X : ℝ =>
      let E := evenBlock X (X ^ θ)
      ((E.filter (fun N => (smallGoldbachCount (h X) N : ℝ) ≤ t X)).card : ℝ) / (E.card : ℝ))
      atTop (𝓝 0) := by
    let b := twinPrimeConst
    have hb : 0 < b := twinPrimeConst_pos
    have he : Tendsto (fun X : ℝ => ((evenBlock X (X ^ θ)).card : ℝ) / X ^ θ) atTop (𝓝 (1 / 2)) :=
      tendsto_evenBlock_card_div_rpow hθpos
    let r := fun X : ℝ => (Real.log X / ((oddPrimesUpTo (h X)).card : ℝ)) * t X
    have hr : Tendsto r atTop (𝓝 0) := by
      convert htSmall using 1
      ext X; dsimp [r]; rw [div_div_eq_mul_div, mul_comm (t X), div_mul_eq_mul_div]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hgap := (tendsto_const_nhds (x := goldbachConst)).sub tendsto_goldbachPartial
    rw [sub_self] at hgap
    obtain ⟨w, ⟨hw, hFw_low⟩, hwGap⟩ := (eventually_primorialApprox_ge_twinPrimeConst.and
      (hgap.eventually (Iio_mem_nhds (show 0 < ε * b ^ 2 / 16 by positivity)))).exists
    have hL2w : Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (fun N =>
        normalizedSmallGoldbachCount X (h X) N - primorialApprox w N))
        atTop (𝓝 (goldbachConst - goldbachPartial w)) := by
      have hcomb := (hG2_lim.sub (((hgProj w hw).1).const_mul 2)).add
        (tendsto_blockL2Sq_primorialApprox hθpos hw)
      rw [show goldbachConst - 2 * goldbachPartial w + goldbachPartial w =
        goldbachConst - goldbachPartial w by ring] at hcomb
      refine hcomb.congr fun X => ?_
      dsimp only [G2]
      unfold blockL2Sq
      dsimp only
      have hsum : (∑ N ∈ evenBlock X (X ^ θ),
          (normalizedSmallGoldbachCount X (h X) N - primorialApprox w N) ^ 2) =
          (∑ N ∈ evenBlock X (X ^ θ), (normalizedSmallGoldbachCount X (h X) N) ^ 2) -
          2 * (∑ N ∈ evenBlock X (X ^ θ), normalizedSmallGoldbachCount X (h X) N * primorialApprox w N) +
          (∑ N ∈ evenBlock X (X ^ θ), (primorialApprox w N) ^ 2) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun N _ => by ring
      rw [hsum]; simp only [one_div]; ring
    filter_upwards [hL2w.eventually (Iio_mem_nhds (show goldbachConst - goldbachPartial w <
        ε * b ^ 2 / 16 by exact hwGap)),
      he.eventually (Ioi_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num)),
      hr.eventually (Iio_mem_nhds (show (0 : ℝ) < b / 2 by positivity)),
      eventually_ge_atTop (2 : ℝ)] with X hL2X heX hrX hX
    let E := evenBlock X (X ^ θ)
    let S := E.filter (fun N => (smallGoldbachCount (h X) N : ℝ) ≤ t X)
    have hY : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) _
    have hEcard : X ^ θ / 4 < (E.card : ℝ) := by
      have := (lt_div_iff₀ hY).mp heX; linarith
    have hEpos : 0 < (E.card : ℝ) := by linarith
    have hS_sq : (S.card : ℝ) * (b / 2) ^ 2 ≤
        ∑ N ∈ E, (normalizedSmallGoldbachCount X (h X) N - primorialApprox w N) ^ 2 := by
      calc (S.card : ℝ) * (b / 2) ^ 2
          = ∑ _N ∈ S, (b / 2) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ N ∈ S, (normalizedSmallGoldbachCount X (h X) N - primorialApprox w N) ^ 2 := by
            apply sum_le_sum; intro N hN
            obtain ⟨hNE, hNt⟩ := mem_filter.mp hN
            have hNeven : Even N := (mem_filter.mp hNE).2
            have hg_le : normalizedSmallGoldbachCount X (h X) N ≤ r X := by
              unfold normalizedSmallGoldbachCount
              exact mul_le_mul_of_nonneg_left hNt
                (div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
            have hdiff_ge : b / 2 ≤ primorialApprox w N - normalizedSmallGoldbachCount X (h X) N := by
              linarith [hFw_low N hNeven]
            nlinarith [sq_nonneg ((primorialApprox w N - normalizedSmallGoldbachCount X (h X) N) - b / 2)]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hS_div : (S.card : ℝ) / X ^ θ * (b / 2) ^ 2 ≤
        blockL2Sq X (X ^ θ) (fun N => normalizedSmallGoldbachCount X (h X) N - primorialApprox w N) := by
      unfold blockL2Sq
      have hmul := mul_le_mul_of_nonneg_left hS_sq (by positivity : 0 ≤ 1 / X ^ θ)
      dsimp only [E] at hmul ⊢
      exact le_trans (le_of_eq (by ring)) hmul
    have hS_lt : (S.card : ℝ) / X ^ θ < ε / 4 := by
      have hb2 : 0 < (b / 2) ^ 2 := by positivity
      have h1 : (S.card : ℝ) / X ^ θ * (b / 2) ^ 2 < ε * b ^ 2 / 16 := hS_div.trans_lt hL2X
      have h2 : ε * b ^ 2 / 16 = (ε / 4) * (b / 2) ^ 2 := by ring
      rw [h2] at h1
      exact lt_of_mul_lt_mul_right h1 hb2.le
    have hfrac_lt : (S.card : ℝ) / (E.card : ℝ) < ε := by
      calc (S.card : ℝ) / (E.card : ℝ)
          ≤ (S.card : ℝ) / (X ^ θ / 4) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hEcard.le
        _ = 4 * ((S.card : ℝ) / X ^ θ) := by ring
        _ < 4 * (ε / 4) := by linarith
        _ = ε := by ring
    change dist ((S.card : ℝ) / (E.card : ℝ)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hEpos.le)]
    exact hfrac_lt
  -- Step 3: Exceptional fraction tends to `0` by monotonicity (`G = 0 ≤ t X`)
  have hexc_lim : Tendsto (fun X : ℝ =>
      (exceptionalEvenCount X (X ^ θ) (h X) : ℝ) / ((evenBlock X (X ^ θ)).card : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ?_ hmiss_lim
    filter_upwards [ht] with X htX
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast card_le_card (by
      intro N hN
      obtain ⟨hNE, hN0⟩ := mem_filter.mp hN
      refine mem_filter.mpr ⟨hNE, ?_⟩
      rw [hN0]; exact_mod_cast htX)
  exact ⟨hM_lim, hmiss_lim, hexc_lim⟩

end Goldbach
