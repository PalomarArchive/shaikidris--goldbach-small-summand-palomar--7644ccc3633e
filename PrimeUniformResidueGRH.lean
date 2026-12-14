module
public import CompleteShiftGRH
public import BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveMangoldtBound
public import DistributionEndpointBridge
public import DistributionMangoldtSource
public import DistributionWindowSupremum

@[expose] public section

/-!
# Uniform residue-class error from primitive Mangoldt estimates

Character orthogonality costs no additional factor of the totient.
Both the principal character and the missing Euler factors are retained.
-/

namespace PrimeShifts
open Finset Real Filter
open BombieriVinogradov.VaughanMeanValue
open scoped Classical

theorem mangoldt_primitive_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : 0 < n) :
    ‖mangoldtTwist χ n - mangoldtTwist χ.primitiveCharacter n‖ ≤
      log q * log n / log 2 := by
  have he : Ioc 0 n = Icc 1 n := by ext k; simp only [mem_Ioc,mem_Icc]; omega
  unfold mangoldtTwist
  rw [he]
  exact (norm_psiCharacterSum_sub_primitive_le_mangoldt χ n).trans
    (BombieriVinogradov.nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne q) hn)

private theorem weighted_all_characters (h : CompletePrimitiveMangoldtEstimate) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ n →
      ∀ χ : DirichletCharacter ℂ q,
        ‖mangoldtTwist χ n - if χ = 1 then (n:ℂ) else 0‖ ≤
          A * √(n:ℝ) * log n ^ 2 := by
  obtain ⟨C,hC,hc⟩ := h
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C+1/log 2,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop (1:ℕ)] with n hh hn q hq hqn χ
  let : NeZero q := ⟨hq.ne'⟩
  have hd := χ.conductor_dvd_level
  have hp := hh χ.conductor (Nat.pos_of_dvd_of_pos hd hq)
    ((Nat.le_of_dvd hq hd).trans hqn) χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have he : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    rw [← DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level,
      χ.changeLevel_primitiveCharacter]
  simp only [he] at hp
  have hl : 0 ≤ log n := log_natCast_nonneg _
  have hs : 1 ≤ √(n:ℝ) := le_sqrt_of_sq_le (by simpa using (Nat.cast_le.mpr hn : ((1:ℕ):ℝ) ≤ n))
  have hlog : log q * log n / log 2 ≤ (1/log 2)*√(n:ℝ)*log n^2 := by
    have hlq := log_le_log (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr hqn)
    calc
      _ ≤ log n * log n / log 2 := by gcongr
      _ = (1/log 2)*1*log n^2 := by ring
      _ ≤ _ := by gcongr
  rw [add_mul,add_mul,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mangoldtTwist χ.primitiveCharacter n) _).trans
    (add_le_add ((mangoldt_primitive_error χ hn).trans hlog) ?_)
  by_cases hχ : χ = 1 <;> simpa only [hχ,ite_true,ite_false] using hp

theorem mangoldt_class_identity {q : ℕ} [NeZero q] (a n : ℕ)
    (ha : a < q) (hc : a.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ *
      (mangoldtTwist χ n - if χ = 1 then (n:ℂ) else 0)) =
      (q.totient:ℂ)*(endpointResidue n q a:ℂ) - n := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr hc
  have hu' : IsUnit (a : ZMod q)⁻¹ := by
    rw [← hu.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  unfold mangoldtTwist
  simp_rw [mul_sub, mul_sum]
  rw [sum_sub_distrib, sum_comm]
  congr 1
  · unfold endpointResidue
    rw [Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp_rw [mul_left_comm _ (ArithmeticFunction.vonMangoldt k : ℂ),← mul_sum,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
      ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha]
    by_cases hk : k % q = a
    · simp [hk, mul_comm]
    · simp [hk,Ne.symm hk]
  · rw [sum_eq_single 1]
    · simp [MulChar.one_apply hu']
    · intro χ _ hχ
      simp [hχ]
    · simp

/-- The endpoint bound holds for every reduced class at every modulus
up to the endpoint, with one constant and one threshold. -/
theorem endpoint_residue_error_of_primitive (h : CompletePrimitiveMangoldtEstimate) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ n →
      ∀ a : ℕ, a < q → a.Coprime q →
        |endpointResidue n q a - (n:ℝ)/q.totient| ≤ A * √(n:ℝ) * log n ^ 2 := by
  obtain ⟨A,hA,he⟩ := weighted_all_characters h
  refine ⟨A,hA,?_⟩
  filter_upwards [he] with n hx q hq hqn a ha hc
  let : NeZero q := ⟨hq.ne'⟩
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  let E := A * √(n:ℝ) * log n ^ 2
  let f (χ : DirichletCharacter ℂ q) := χ (a:ZMod q)⁻¹ *
    (mangoldtTwist χ n - if χ = 1 then (n:ℂ) else 0)
  have hb (χ : DirichletCharacter ℂ q) : ‖f χ‖ ≤ E := by
    unfold f
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    unfold E
    by_cases hχ : χ = 1 <;> simpa only [hχ,ite_true,ite_false] using (hx q hq hqn χ)
  have hs := (norm_sum_le univ f).trans (sum_le_sum fun χ _ => hb χ)
  dsimp only [f] at hs
  rw [mangoldt_class_identity a n ha hc, sum_const, card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul] at hs
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_div_cancel₀ _ hp.ne']
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  exact hs

/-- The real-endpoint version keeps the floor loss. It is uniform over
all integer moduli up to T/2, including modulus one. -/
theorem real_endpoint_residue_error_of_primitive (h : CompletePrimitiveMangoldtEstimate) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ T/2 →
      ∀ a : ℕ, a < q → a.Coprime q → ∀ u : ℝ, T/2 ≤ u → u ≤ 2*T →
        |endpointResidue ⌊u⌋₊ q a - u/q.totient| ≤ B * √T * log T ^ 2 := by
  obtain ⟨A,hA,he⟩ := endpoint_residue_error_of_primitive h
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨8*A+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*(N:ℝ)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with T hT hNT hL q hq hqT a ha hc u hu hu'
  have ht : 0 < T := by linarith
  have h0 : 0 < u := by linarith
  have hn := Nat.floor_le h0.le
  have hq' : q ≤ ⌊u⌋₊ := (Nat.le_floor_iff h0.le).mpr (hqT.trans hu)
  have hf : 1 ≤ (⌊u⌋₊:ℝ) := by exact_mod_cast (show 1 ≤ ⌊u⌋₊ from Nat.le_trans hq hq')
  have hcount := hN ⌊u⌋₊ ((Nat.le_floor_iff h0.le).mpr (by linarith)) q hq hq' a ha hc
  have hlog : log ⌊u⌋₊ ≤ 2*log T := by
    have he := log_le_log (by linarith : 0 < (⌊u⌋₊:ℝ))
      (hn.trans (show u ≤ T^2 by nlinarith))
    rwa [log_pow,Nat.cast_ofNat] at he
  have hs : √(⌊u⌋₊:ℝ) ≤ 2 * √T := by
    rw [← sqrt_sq (by positivity : 0 ≤ 2 * √T),mul_pow,sq_sqrt ht.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hQ : 1 ≤ (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hrem : |(⌊u⌋₊:ℝ)/q.totient-u/q.totient| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_nonpos (sub_nonpos.mpr hn),
      abs_of_pos (show (0:ℝ) < q.totient by linarith)]
    exact div_le_one_of_le₀ (by linarith [Nat.lt_floor_add_one u]) (by linarith)
  have hfL := log_nonneg hf
  have hbig : 1 ≤ √T * log T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (le_sqrt_of_sq_le (by linarith)) (one_le_pow₀ hL)
  rw [show endpointResidue ⌊u⌋₊ q a - u/q.totient =
    (endpointResidue ⌊u⌋₊ q a - (⌊u⌋₊:ℝ)/q.totient) +
    ((⌊u⌋₊:ℝ)/q.totient-u/q.totient) by ring]
  refine (abs_add_le _ _).trans ?_
  have hmain := hcount.trans
    (show A * √(⌊u⌋₊:ℝ) * log ⌊u⌋₊ ^ 2 ≤ A * (2*√T) * (2*log T)^2 by gcongr)
  exact (add_le_add hmain (hrem.trans hbig)).trans_eq (by ring)

/-- Uniform source error on all real windows up to the block size. -/
theorem source_maximum_error_of_primitive (h : CompletePrimitiveMangoldtEstimate) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ H : ℝ, H ≤ T →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ T/2 →
        sourceWindowMaximum sourceMangoldtKernel T H q ≤ B * √T * log T ^ 2 := by
  obtain ⟨B,hB,he⟩ := real_endpoint_residue_error_of_primitive h
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with T ht hT H hH q hq hqT
  apply csSup_le (show (sourceWindowValues sourceMangoldtKernel T H q).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro r (rfl|⟨a,z,l,ha,hc,hz,hz',hl,hl',rfl⟩)
  · positivity
  have he := ht q hq hqT a ha hc
  have h₁ := he (z+l) (by linarith) (by linarith)
  have h₂ := he z hz (by linarith)
  rw [sourceMangoldtKernel, residue_interval_eq_endpoint_sub _ _ _ _
    (Nat.floor_mono (by linarith : z ≤ z+l))]
  rw [show endpointResidue ⌊z+l⌋₊ q a-endpointResidue ⌊z⌋₊ q a-l/q.totient =
    (endpointResidue ⌊z+l⌋₊ q a-(z+l)/q.totient) -
    (endpointResidue ⌊z⌋₊ q a-z/q.totient) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end PrimeShifts
