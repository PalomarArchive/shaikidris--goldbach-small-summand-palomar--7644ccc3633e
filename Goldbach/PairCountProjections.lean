module
public import Goldbach.PairCountResidues
public import Mathlib.Data.Nat.Periodic
@[expose] public section

/-! # The count projections from ordinary block prime supply -/

namespace Goldbach

open Filter Finset
open scoped Topology

private def reducedResidues (M : ℕ) : Finset ℕ :=
  (range M).filter (fun b => b.Coprime M)

private theorem coprime_mod_iff (b M : ℕ) : (b % M).Coprime M ↔ b.Coprime M := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [Nat.gcd_comm (b % M) M, Nat.gcd_rec, Nat.mod_mod,
    ← Nat.gcd_rec M b, Nat.gcd_comm M b]

private theorem sum_reducedResidues_unit_mul (M u : ℕ) (hM : 0 < M) (hu : u.Coprime M)
    (f : ℕ → ℝ) :
    (∑ b ∈ reducedResidues M, f ((u * b) % M)) = ∑ b ∈ reducedResidues M, f b := by
  let P := reducedResidues M
  let g := fun b => (u * b) % M
  have hMap : Set.MapsTo g P P := by
    intro b hb
    have hb' := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM), (coprime_mod_iff _ _).mpr (hu.mul_left hb')⟩
  have hInj : Set.InjOn g P := by
    intro b hb d hd he
    have h : u * b ≡ u * d [MOD M] := he
    have hm := h.cancel_left_of_coprime (by
      rw [Nat.gcd_comm]
      exact hu)
    exact hm.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hb).1) (mem_range.mp (mem_filter.mp hd).1)
  exact sum_nbij g hMap hInj (surjOn_of_injOn_of_card_le g hMap hInj le_rfl) (fun _ _ => rfl)

private theorem primorialApprox_unit_mul (w u b : ℕ) (hw : 3 ≤ w)
    (hu : u.Coprime (primorial w)) :
    primorialApprox w ((u * b) % primorial w) = primorialApprox w (b % primorial w) := by
  let M := primorial w
  let A := (u * b) % M
  let B := b % M
  have hdiv (r : ℕ) (hrP : r.Prime) (hrw : r < w) : r ∣ A ↔ r ∣ B := by
    have hrM : r ∣ M := dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hrw, hrP⟩)
    have hrU : ¬ r ∣ u := by
      intro h
      have hOne := Nat.dvd_gcd h hrM
      rw [show u.gcd M = 1 from hu] at hOne
      exact hrP.not_dvd_one hOne
    simp only [A, B, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hrM]
    have hm : r ∣ u * b ↔ r ∣ b :=
      ⟨fun h => (hrP.dvd_mul.mp h).resolve_left hrU, fun h => dvd_mul_of_dvd_right h u⟩
    exact Nat.dvd_iff_mod_eq_zero.symm.trans (hm.trans Nat.dvd_iff_mod_eq_zero)
  have heven : Even A ↔ Even B := by
    simp only [even_iff_two_dvd]
    exact hdiv 2 Nat.prime_two (by omega)
  change primorialApprox w A = primorialApprox w B
  by_cases hA : Even A
  · rw [primorialApprox_eq_localProd hw hA, primorialApprox_eq_localProd hw (heven.mp hA)]
    congr 1
    apply prod_congr rfl
    intro p hp
    obtain ⟨hr, hP, _⟩ := mem_filter.mp hp
    simp only [primorialLocalFactor, hdiv p hP (mem_range.mp hr)]
  · rw [primorialApprox_eq_zero_of_odd hw (Nat.not_even_iff_odd.mp hA),
      primorialApprox_eq_zero_of_odd hw (Nat.not_even_iff_odd.mp (fun hB => hA (heven.mpr hB)))]

private theorem convolutionKernel_unit_const {M : ℕ} (hM : 0 < M) (u : ℕ)
    (hu : u.Coprime M) (J : ℕ → ℝ)
    (hJ : ∀ n, J ((u * n) % M) = J (n % M)) :
    (∑ b ∈ range M, reducedClassMass M b * J ((b + u) % M)) =
      ∑ b ∈ range M, reducedClassMass M b * J ((b + 1) % M) := by
  let P := reducedResidues M
  have hform (a : ℕ) :
      (∑ b ∈ range M, reducedClassMass M b * J ((b + a) % M)) =
        (1 / (Nat.totient M : ℝ)) * ∑ b ∈ P, J ((b + a) % M) := by
    rw [mul_sum]
    unfold P reducedResidues
    rw [sum_filter]
    apply sum_congr rfl
    intro b _
    simp only [reducedClassMass]
    split_ifs <;> simp
  rw [hform, hform]
  congr 1
  calc
    _ = ∑ b ∈ P, J ((((u * b) % M) + u) % M) :=
      (sum_reducedResidues_unit_mul M u hM hu (fun b => J ((b + u) % M))).symm
    _ = _ := by
      apply sum_congr rfl
      intro b _
      have hr : (((u * b) % M) + u) % M = (u * (b + 1)) % M := by
        have ht := (Nat.mod_modEq (u * b) M).add_right u
        change (((u * b) % M) + u) % M = (u * b + u) % M at ht
        rw [Nat.mul_add, Nat.mul_one]
        exact ht
      rw [hr, hJ]

private theorem sum_reducedClassMass_one (M : ℕ) (hM : 0 < M) :
    (∑ b ∈ range M, reducedClassMass M b) = 1 := by
  have hc : (reducedResidues M).card = Nat.totient M := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact filter_congr fun b _ => Nat.coprime_comm
  calc
    _ = ∑ b ∈ reducedResidues M, (1 / (Nat.totient M : ℝ)) := by
      simp only [reducedClassMass, reducedResidues, sum_filter]
    _ = 1 := by
      rw [sum_const, nsmul_eq_mul, hc]
      have hp : (Nat.totient M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hM).ne'
      field_simp

private theorem sum_add_residue_reindex (M b : ℕ) (hM : 0 < M) (f g : ℕ → ℝ) :
    (∑ c ∈ range M, f c * g ((b + c) % M)) =
      ∑ a ∈ range M, f ((a + M - b % M) % M) * g a := by
  let shift := fun c => (b + c) % M
  have hMap : Set.MapsTo shift (range M) (range M) :=
    fun c _ => mem_range.mpr (Nat.mod_lt _ hM)
  have hInj : Set.InjOn shift (range M) := by
    intro c hc d hd he
    have h : b + c ≡ b + d [MOD M] := he
    exact (Nat.ModEq.add_left_cancel' b h).eq_of_lt_of_lt (mem_range.mp hc) (mem_range.mp hd)
  apply sum_nbij shift hMap hInj (surjOn_of_injOn_of_card_le shift hMap hInj le_rfl)
  intro c hc
  have he := (add_mod_eq_iff_complement M (shift c) b c hM (Nat.mod_lt _ hM)).mp rfl
  rw [Nat.mod_eq_of_lt (mem_range.mp hc)] at he
  rw [← he]

private theorem weighted_convolution_exchange (M : ℕ) (hM : 0 < M) (A B J : ℕ → ℝ) :
    (∑ a ∈ range M, ∑ b ∈ range M, A b * B ((a + M - b) % M) * J a) =
      ∑ c ∈ range M, B c * ∑ b ∈ range M, A b * J ((b + c) % M) := by
  rw [sum_comm]
  have hrow (b : ℕ) (hb : b ∈ range M) :
      (∑ a ∈ range M, A b * B ((a + M - b) % M) * J a) =
        ∑ c ∈ range M, B c * (A b * J ((b + c) % M)) := by
    have he := sum_add_residue_reindex M b hM B (fun a => A b * J a)
    rw [Nat.mod_eq_of_lt (mem_range.mp hb)] at he
    rw [he]
    exact sum_congr rfl (fun _ _ => by ring)
  calc
    _ = ∑ b ∈ range M, ∑ c ∈ range M, B c * (A b * J ((b + c) % M)) := sum_congr rfl hrow
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => (mul_sum _ _ _).symm)

private theorem convolutionKernel_eq_weighted_profile (w u : ℕ) (hu : u.Coprime (primorial w))
    (J : ℕ → ℝ) (hJ : ∀ v : ℕ, v.Coprime (primorial w) → ∀ n : ℕ,
      J ((v * n) % primorial w) = J (n % primorial w)) :
    (∑ b ∈ range (primorial w), reducedClassMass (primorial w) b *
      J ((b + u) % primorial w)) =
      ∑ a ∈ range (primorial w), (primorialApprox w a / (primorial w : ℝ)) * J a := by
  let M := primorial w
  let r := reducedClassMass M
  let K := ∑ b ∈ range M, r b * J ((b + 1) % M)
  have hM : 0 < M := primorial_pos w
  have hrow (a : ℕ) (ha : a.Coprime M) :
      (∑ b ∈ range M, r b * J ((b + a) % M)) = K :=
    convolutionKernel_unit_const hM a ha J (hJ a ha)
  change (∑ b ∈ range M, r b * J ((b + u) % M)) =
    ∑ a ∈ range M, (primorialApprox w a / (M : ℝ)) * J a
  rw [hrow u hu]
  have hmass : (∑ c ∈ range M, r c * ∑ b ∈ range M, r b * J ((b + c) % M)) = K := by
    calc
      _ = ∑ c ∈ range M, r c * K := by
        apply sum_congr rfl
        intro c _
        by_cases hc : c.Coprime M
        · rw [hrow c hc]
        · simp [r, reducedClassMass, hc]
      _ = _ := by rw [← sum_mul, sum_reducedClassMass_one M hM, one_mul]
  rw [← hmass, ← weighted_convolution_exchange M hM]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul]
  rw [convolution_reducedClassMass w a]

/-- The ordinary prime-number-theorem normalization on the prescribed block. -/
def BlockPrimeCountMean (θ : ℝ) : Prop :=
  Tendsto (fun X : ℝ => (Real.log X / X ^ θ) *
    ((PrimeShifts.primesInBlock X (X ^ θ)).card : ℝ)) atTop (𝓝 1)

private theorem sum_blockPrimeResidue_card (X Y : ℝ) (M : ℕ) (hM : 0 < M) :
    (∑ a ∈ range M, ((blockPrimeResidue X Y M a).card : ℝ)) =
      ((PrimeShifts.primesInBlock X Y).card : ℝ) := by
  have hmap : ∀ q ∈ PrimeShifts.primesInBlock X Y, q % M ∈ range M :=
    fun q _ => mem_range.mpr (Nat.mod_lt _ hM)
  have hsum := sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℝ))
  simpa only [blockPrimeResidue, sum_const, nsmul_eq_mul, mul_one] using hsum

private theorem blockPrimeResidue_card_zero_of_not_coprime (X Y : ℝ) (M a : ℕ)
    (hM : 0 < M) (hX : (M : ℝ) ≤ X) (ha : ¬ a.Coprime M) :
    (blockPrimeResidue X Y M a).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hqBlock, hqres⟩ := mem_filter.mp hq
  obtain ⟨hqrange, hp⟩ := mem_filter.mp hqBlock
  have hqgt := (Nat.le_floor hX).trans_lt (mem_Ioc.mp hqrange).1
  have hcop := hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hqgt) (Nat.le_of_dvd hM hd))
  exact ha (hqres ▸ (coprime_mod_iff q M).mpr hcop)

private theorem proj_kernel_discrepancy_le (M : ℕ) (hM : 0 < M)
    (A r B J : ℕ → ℝ) (k : ℝ) (hB : ∀ c ∈ range M, 0 ≤ B c)
    (hBzero : ∀ c ∈ range M, ¬ c.Coprime M → B c = 0)
    (hk : ∀ c : ℕ, c.Coprime M → (∑ b ∈ range M, r b * J ((b + c) % M)) = k) :
    |(∑ c ∈ range M, B c * ∑ b ∈ range M, A b * J ((b + c) % M)) -
      (∑ c ∈ range M, B c) * k| ≤
      (∑ c ∈ range M, B c) * ((∑ b ∈ range M, |A b - r b|) * ∑ a ∈ range M, |J a|) := by
  rw [sum_mul, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro c hc
  by_cases hcop : c.Coprime M
  · rw [← mul_sub, abs_mul, abs_of_nonneg (hB c hc), ← hk c hcop, ← sum_sub_distrib]
    simp_rw [← sub_mul]
    apply mul_le_mul_of_nonneg_left _ (hB c hc)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro b _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (fun a _ => abs_nonneg (J a)) (mem_range.mpr (Nat.mod_lt _ hM))) (abs_nonneg _)
  · simp [hBzero c hc hcop]

private theorem proj_class_discrepancy_le (M : ℕ) (C D J : ℕ → ℝ) (e : ℝ)
    (h : ∀ a ∈ range M, |C a - D a| ≤ e) :
    |(∑ a ∈ range M, C a * J a) - ∑ a ∈ range M, D a * J a| ≤
      e * ∑ a ∈ range M, |J a| := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro a ha
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h a ha) (abs_nonneg _)

/-- A periodic test invariant under multiplication by units has its
Goldbach projection from the ordinary large-prime block mean. -/
theorem tendsto_goldbachCount_projection_of_blockPrimeCountMean {θ : ℝ} (hθ : 0 < θ)
    (h : ℝ → ℕ) (hh : ∀ᶠ X : ℝ in atTop, 3 ≤ h X)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2)
    (hsmall : SmallPrimeResidueFrequencies h) (hbig : BlockPrimeCountMean θ)
    (w : ℕ) (hw : 3 ≤ w) (J : ℕ → ℝ)
    (hper : ∀ n, J n = J (n % primorial w))
    (hunit : ∀ u : ℕ, u.Coprime (primorial w) → ∀ n : ℕ,
      J ((u * n) % primorial w) = J (n % primorial w)) :
    Tendsto (fun X : ℝ => (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ),
      normalizedSmallGoldbachCount X (h X) N * J N) atTop
      (𝓝 (∑ a ∈ range (primorial w), (primorialApprox w a / (primorial w : ℝ)) * J a)) := by
  let M := primorial w
  have hM : 0 < M := primorial_pos w
  let r := reducedClassMass M
  let k := ∑ a ∈ range M, (primorialApprox w a / (M : ℝ)) * J a
  let D := ∑ a ∈ range M, |J a|
  let A := fun (X : ℝ) b => ((smallPrimeResidue (h X) M b).card : ℝ) /
    ((oddPrimesUpTo (h X)).card : ℝ)
  let B := fun (X : ℝ) c => (Real.log X / X ^ θ) *
    ((blockPrimeResidue X (X ^ θ) M c).card : ℝ)
  let W := fun (X : ℝ) a => ∑ b ∈ range M, A X b * B X ((a + M - b) % M)
  let Q := fun X : ℝ => ∑ a ∈ range M, W X a * J a
  let C := fun (X : ℝ) a => (1 / X ^ θ) *
    ∑ N ∈ (evenBlock X (X ^ θ)).filter (fun N => N % M = a),
      normalizedSmallGoldbachCount X (h X) N
  have hBsum : Tendsto (fun X => ∑ c ∈ range M, B X c) atTop (𝓝 1) := by
    refine hbig.congr fun X => ?_
    dsimp only [B]
    rw [← mul_sum, sum_blockPrimeResidue_card X _ M hM]
  have hAsum : Tendsto (fun X => ∑ b ∈ range M, |A X b - r b|) atTop (𝓝 0) := by
    have hlim := tendsto_finsetSum (range M) (fun b hb =>
      ((hsmall w hw b hb).sub (tendsto_const_nhds (x := r b))).abs)
    simpa only [A, r, M, sub_self, abs_zero, sum_const_zero] using hlim
  have hErr : Tendsto (fun X => (∑ c ∈ range M, B X c) *
      ((∑ b ∈ range M, |A X b - r b|) * D)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using hBsum.mul (hAsum.mul_const D)
  have hDiff : Tendsto (fun X => Q X - (∑ c ∈ range M, B X c) * k) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs, sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hErr
    filter_upwards [eventually_ge_atTop (max 1 (M : ℝ))] with X hX
    have hX₁ : 1 ≤ X := (le_max_left _ _).trans hX
    have hMX : (M : ℝ) ≤ X := (le_max_right _ _).trans hX
    have hY : 0 ≤ X ^ θ := Real.rpow_nonneg (by linarith) _
    have hBc (c : ℕ) (_ : c ∈ range M) : 0 ≤ B X c :=
      mul_nonneg (div_nonneg (Real.log_nonneg hX₁) hY) (Nat.cast_nonneg _)
    have hBzero (c : ℕ) (_ : c ∈ range M) (hn : ¬ c.Coprime M) : B X c = 0 := by
      simp only [B, blockPrimeResidue_card_zero_of_not_coprime X _ M c hM hMX hn,
        Nat.cast_zero, mul_zero]
    have hKernel (c : ℕ) (hc : c.Coprime M) :
        (∑ b ∈ range M, r b * J ((b + c) % M)) = k :=
      convolutionKernel_eq_weighted_profile w c hc J hunit
    have hId : Q X = ∑ c ∈ range M, B X c * ∑ b ∈ range M, A X b * J ((b + c) % M) := by
      dsimp only [Q, W]
      simp_rw [sum_mul]
      exact weighted_convolution_exchange M hM (A X) (B X) J
    rw [hId]
    exact proj_kernel_discrepancy_le M hM (A X) r (B X) J k hBc hBzero hKernel
  have hQ : Tendsto Q atTop (𝓝 k) := by
    simpa only [sub_add_cancel, one_mul, zero_add] using hDiff.add (hBsum.mul_const k)
  have hTail : Tendsto (fun X : ℝ => ((h X : ℝ) * Real.log X / X ^ θ) * D) atTop (𝓝 0) := by
    have ht : Tendsto (fun X : ℝ => Real.log X ^ 3 / X ^ θ) atTop (𝓝 0) := by
      refine (isLittleO_log_rpow_rpow_atTop (s := θ) (3 : ℝ) hθ).tendsto_div_nhds_zero.congr fun X => ?_
      exact congrArg (fun v : ℝ => v / X ^ θ) (Real.rpow_natCast (Real.log X) 3)
    have hbase : Tendsto (fun X : ℝ => (h X : ℝ) * Real.log X / X ^ θ) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ ht
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX))
          (Real.rpow_nonneg (by linarith) _)
      · filter_upwards [hcap, eventually_ge_atTop (1 : ℝ)] with X hH hX
        apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
        calc
          _ ≤ Real.log X ^ 2 * Real.log X := mul_le_mul_of_nonneg_right hH (Real.log_nonneg hX)
          _ = _ := by ring
    simpa only [zero_mul] using hbase.mul_const D
  have hShort : Tendsto (fun X : ℝ => Real.log X ^ 2 / X) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_rpow_atTop (s := 1) (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero.congr fun X => ?_
    rw [Real.rpow_one]
    exact congrArg (fun v : ℝ => v / X) (Real.rpow_natCast (Real.log X) 2)
  have hProj :
      Tendsto (fun X => (∑ a ∈ range M, C X a * J a) - Q X) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs, sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hTail
    filter_upwards [hh, hcap, hShort.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      eventually_ge_atTop (4 : ℝ)] with X hxH hxCap hxShort hX
    have hXpos : 0 < X := by linarith
    have hY : 0 < X ^ θ := Real.rpow_pos_of_pos hXpos _
    have hxSmall : Real.log X ^ 2 < (1 / 2 : ℝ) * X := by
      apply (div_lt_iff₀ hXpos).mp
      exact hxShort
    have hhX : (h X : ℝ) + 2 ≤ X := by linarith
    have hbound (a : ℕ) (ha : a ∈ range M) :
        |C X a - W X a| ≤ (h X : ℝ) * Real.log X / X ^ θ :=
      normalizedSmallGoldbachCount_classMoment_boundary X (X ^ θ) (h X) M a hhX hY hxH hM (mem_range.mp ha)
    exact proj_class_discrepancy_le M (C X) (W X) J _ hbound
  have hMain : Tendsto (fun X => ∑ a ∈ range M, C X a * J a) atTop (𝓝 k) := by
    simpa only [sub_add_cancel, zero_add] using hProj.add hQ
  refine hMain.congr fun X => ?_
  let g := normalizedSmallGoldbachCount X (h X)
  let E := evenBlock X (X ^ θ)
  have hres : ∀ N ∈ E, N % M ∈ range M := fun N _ => mem_range.mpr (Nat.mod_lt N hM)
  rw [← sum_fiberwise_of_maps_to hres (fun N => g N * J N), mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [hper n, (mem_filter.mp hn).2]

private theorem weightedProfile_primorial_eq (w : ℕ) (hw : 3 ≤ w) :
    (∑ a ∈ range (primorial w), (primorialApprox w a / (primorial w : ℝ)) * primorialApprox w a) =
      goldbachPartial w := by
  let M := primorial w
  let F := primorialApprox w
  calc
    _ = (1 / (M : ℝ)) * ∑ a ∈ range M, (F a)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [← period_meanSq_primorialApprox hw]
      change (1 / (M : ℝ)) * (∑ a ∈ range M, (F a)^2) =
        (1 / (M : ℝ)) * ∑ a ∈ (range M).filter Even, (F a)^2
      congr 1
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha hnot
      have ho := Nat.not_even_iff_odd.mp (fun he => hnot (mem_filter.mpr ⟨ha, he⟩))
      simp [F, primorialApprox_eq_zero_of_odd hw ho]

/-- The reciprocal primorial projection has its exact half-length
normalization on a full period. -/
theorem weightedProfile_invPrimorial_eq (w : ℕ) (hw : 3 ≤ w)
    (hF : ∀ n : ℕ, Even n → 0 < primorialApprox w n) :
    (∑ a ∈ range (primorial w), (primorialApprox w a / (primorial w : ℝ)) * (primorialApprox w a)⁻¹) =
      1 / 2 := by
  let M := primorial w
  let F := primorialApprox w
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (primorial_pos w)
  have hEven := primorial_even hw
  have hdiv : (((M / 2 : ℕ) : ℝ)) = (M : ℝ) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    obtain ⟨k, hk⟩ := (show Even M from hEven)
    exact_mod_cast (show M / 2 * 2 = M by omega)
  have hcard : ((range M).filter Even).card = M / 2 := by
    rw [← card_range (M / 2)]
    symm
    obtain ⟨k, hk⟩ := (show Even M from hEven)
    refine card_bij (fun n _ => 2 * n) ?_ ?_ ?_
    · intro n hn
      have hn' := mem_range.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨n, by omega⟩⟩
    · intro n _ m _ heq
      omega
    · intro n hn
      obtain ⟨hnM, m, hm⟩ := mem_filter.mp hn
      have hn' := mem_range.mp hnM
      exact ⟨m, mem_range.mpr (by omega), by omega⟩
  calc
    _ = ∑ a ∈ range M, if Even a then (1 / (M : ℝ)) else 0 := by
      apply sum_congr rfl
      intro a _
      split_ifs with ha
      · have hFa : F a ≠ 0 := (hF a ha).ne'
        change (F a / (M : ℝ)) * (F a)⁻¹ = 1 / (M : ℝ)
        field_simp [hM.ne', hFa]
      · simp [primorialApprox_eq_zero_of_odd hw (Nat.not_even_iff_odd.mp ha)]
    _ = (1 / (M : ℝ)) * (((range M).filter Even).card : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by rw [hcard, hdiv]; field_simp [hM.ne']

/-- The two Goldbach count projections used by the logarithmic-cutoff
majorant argument. -/
def SmallGoldbachCountProjections (θ : ℝ) (h : ℝ → ℕ) : Prop :=
  ∀ w : ℕ, 3 ≤ w →
    Tendsto (fun X : ℝ => (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ),
      normalizedSmallGoldbachCount X (h X) N * primorialApprox w N)
      atTop (𝓝 (goldbachPartial w)) ∧
    ((∀ n : ℕ, Even n → 0 < primorialApprox w n) →
      Tendsto (fun X : ℝ => (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ),
        normalizedSmallGoldbachCount X (h X) N / primorialApprox w N) atTop (𝓝 (1 / 2)))

/-- Both count projections follow from the ordinary large-prime mean
and small-prime residue frequencies. -/
theorem smallGoldbachCountProjections_of_blockPrimeCountMean {θ : ℝ} (hθ : 0 < θ)
    (h : ℝ → ℕ) (hh : ∀ᶠ X : ℝ in atTop, 3 ≤ h X)
    (hcap : ∀ᶠ X : ℝ in atTop, (h X : ℝ) ≤ (Real.log X)^2)
    (hsmall : SmallPrimeResidueFrequencies h) (hbig : BlockPrimeCountMean θ) :
    SmallGoldbachCountProjections θ h := by
  intro w hw
  let F := primorialApprox w
  have hperiod : Function.Periodic F (primorial w) := primorialApprox_periodic w
  have hper : ∀ n : ℕ, F n = F (n % primorial w) :=
    fun n => (hperiod.map_mod_nat n).symm
  constructor
  · have ht := tendsto_goldbachCount_projection_of_blockPrimeCountMean hθ h hh hcap hsmall hbig
      w hw F hper (fun u hu n => primorialApprox_unit_mul w u n hw hu)
    simpa only [F, weightedProfile_primorial_eq w hw] using ht
  · intro hF
    have ht := tendsto_goldbachCount_projection_of_blockPrimeCountMean hθ h hh hcap hsmall hbig
      w hw (fun n => (F n)⁻¹) (fun n => congrArg (fun z : ℝ => z⁻¹) (hper n))
      (fun u hu n => congrArg (fun z : ℝ => z⁻¹) (primorialApprox_unit_mul w u n hw hu))
    have hconst :
        (∑ a ∈ range (primorial w), (F a / (primorial w : ℝ)) * (F a)⁻¹) = 1 / 2 :=
      weightedProfile_invPrimorial_eq w hw hF
    rw [hconst] at ht
    simpa only [F, ← div_eq_mul_inv] using ht

#print axioms weightedProfile_invPrimorial_eq
#print axioms tendsto_goldbachCount_projection_of_blockPrimeCountMean
#print axioms smallGoldbachCountProjections_of_blockPrimeCountMean

end Goldbach
