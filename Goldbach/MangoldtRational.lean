module
public import Goldbach.MangoldtRationalOrthogonality
public import PrimeUniformResidueGRH
public import Mathlib.Data.Nat.Periodic

@[expose] public section

/-! # Complete periodic von Mangoldt estimates under Dirichlet GRH -/

namespace Goldbach

open Finset Filter Real PrimeShifts
open ArithmeticFunction hiding log
open scoped Classical

/-- Subtract the constant reduced-residue main term from the weighted
Mangoldt sum through the inclusive endpoint. -/
noncomputable def mangoldtPeriodicDiscrepancy (q n : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ k ∈ Ioc 0 n, (vonMangoldt k : ℂ) * f k) -
    (n : ℂ) / q.totient * (∑ a ∈ phaseReducedResidues q, f a)

private noncomputable def phaseTwistError {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  mangoldtTwist χ n - if χ = 1 then (n:ℂ) else 0

private theorem phase_endpoint_sum {q n : ℕ} [NeZero q]
    (f : ℕ → ℂ) (hf : ∀ k, f k = f (k % q)) :
    (∑ a ∈ phaseReducedResidues q, f a * (endpointResidue n q a : ℂ)) =
      ∑ k ∈ (Ioc 0 n).filter (fun k => k.Coprime q), (vonMangoldt k : ℂ) * f k := by
  unfold endpointResidue
  have he (k a : ℕ) : ((if k % q = a then vonMangoldt k else 0 : ℝ) : ℂ) =
      if k % q = a then (vonMangoldt k : ℂ) else 0 := by
    split <;> simp_all
  simp_rw [Complex.ofReal_sum, he, mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  have hc : (k % q).Coprime q ↔ k.Coprime q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec q k, Nat.gcd_comm q k]
  have ha : k % q ∈ phaseReducedResidues q ↔ k.Coprime q := by
    simp [phaseReducedResidues, Nat.mod_lt _ (NeZero.pos q), hc]
  by_cases hk : k.Coprime q
  · rw [ite_eq_left hk, sum_eq_single_of_mem (k % q) (ha.mpr hk)]
    · rw [ite_eq_left rfl, hf k, mul_comm]
    · intro b _ hb
      simp [Ne.symm hb]
  · rw [ite_eq_right hk]
    apply sum_eq_zero
    intro a hmem
    have hne : k % q ≠ a := by
      rintro rfl
      exact hk (ha.mp hmem)
    simp [hne]

set_option maxHeartbeats 800000 in
private theorem phase_unit_discrepancy_le {q n : ℕ} [NeZero q]
    (f : ℕ → ℂ) (hf : ∀ k, f k = f (k % q)) (hfn : ∀ k, ‖f k‖ ≤ 1)
    {E : ℝ} (hE : 0 ≤ E) (hχ : ∀ χ : DirichletCharacter ℂ q, ‖phaseTwistError χ n‖ ≤ E) :
    ‖(∑ k ∈ (Ioc 0 n).filter (fun k => k.Coprime q), (vonMangoldt k : ℂ) * f k) -
        (n : ℂ) / q.totient * (∑ a ∈ phaseReducedResidues q, f a)‖ ≤
      √(q.totient : ℝ) * E := by
  let D := (∑ k ∈ (Ioc 0 n).filter (fun k => k.Coprime q), (vonMangoldt k : ℂ) * f k) -
      (n : ℂ) / q.totient * (∑ a ∈ phaseReducedResidues q, f a)
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have heq : (∑ χ : DirichletCharacter ℂ q, residuePhaseCoeff f χ * phaseTwistError χ n) =
      (q.totient : ℂ) * D := by
    simp_rw [residuePhaseCoeff, sum_mul]
    rw [sum_comm]
    trans ∑ a ∈ phaseReducedResidues q, f a * ((q.totient : ℂ)*(endpointResidue n q a : ℂ) - n)
    · refine sum_congr rfl fun a ha => ?_
      have ha' := mem_filter.mp ha
      have hu := (ZMod.isUnit_iff_coprime a q).mpr ha'.2
      unfold phaseTwistError
      simp_rw [mul_assoc, phaseChar_conj _ _ hu]
      rw [← mul_sum]
      apply congrArg (fun z : ℂ => f a * z)
      refine Eq.trans ?_ (mangoldt_class_identity a n (mem_range.mp ha'.1) ha'.2)
      refine sum_congr rfl fun χ _ => ?_
      by_cases hχ : χ = 1 <;> simp only [hχ, ite_true, ite_false]
    · simp_rw [mul_sub, mul_left_comm _ (q.totient : ℂ), mul_comm _ (n : ℂ)]
      rw [sum_sub_distrib, ← mul_sum, phase_endpoint_sum f hf, ← mul_sum]
      dsimp only [D]
      rw [mul_sub, ← mul_assoc _ (_ / _) _, mul_div_cancel₀ _ hφ]
  have h : ‖∑ χ : DirichletCharacter ℂ q, residuePhaseCoeff f χ * phaseTwistError χ n‖ ≤
      ∑ χ : DirichletCharacter ℂ q, ‖residuePhaseCoeff f χ‖ * E := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hχ χ) (norm_nonneg _)
  rw [heq, norm_mul, Complex.norm_natCast, ← sum_mul] at h
  have hh := h.trans (mul_le_mul_of_nonneg_right (residuePhaseCoeff_norm_sum_le f hfn) hE)
  change ‖D‖ ≤ _
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_assoc] using hh)

private theorem phase_term_norm_le {f : ℕ → ℂ} (hf : ∀ k, ‖f k‖ ≤ 1) (k : ℕ) :
    ‖(vonMangoldt k : ℂ) * f k‖ ≤ vonMangoldt k := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (hf k)

private theorem phase_noncoprime_mass_le {q n : ℕ} (hq : 0 < q) (hn : 0 < n)
    (f : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) :
    ‖∑ k ∈ (Ioc 0 n).filter (fun k => ¬k.Coprime q), (vonMangoldt k : ℂ) * f k‖ ≤
      log q * log n / log 2 := by
  have he : Ioc 0 n = Icc 1 n := by ext k; simp only [mem_Ioc, mem_Icc]; omega
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => phase_term_norm_le hf k).trans ?_)
  exact BombieriVinogradov.nonCoprimeMangoldtSum_le_log_mul_log hq.ne' hn

private theorem phase_discrepancy_trivial {q n : ℕ} (hq : 0 < q)
    (f : ℕ → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) :
    ‖mangoldtPeriodicDiscrepancy q n f‖ ≤ (n : ℝ) * (1 + log n) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hmain : ‖(n : ℂ) / q.totient * (∑ a ∈ phaseReducedResidues q, f a)‖ ≤ n := by
    have hm := (norm_sum_le (phaseReducedResidues q) f).trans (sum_le_sum fun a _ => hf a)
    simp only [sum_const, nsmul_eq_mul, mul_one, phaseReducedResidues_card] at hm
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (div_mul_cancel₀ _ hφ.ne')
  have hsum : ‖∑ k ∈ Ioc 0 n, (vonMangoldt k : ℂ) * f k‖ ≤ (n:ℝ) * log n := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Ioc 0 n, log n :=
        sum_le_sum fun k hk => (phase_term_norm_le hf k).trans
          (vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (mem_Ioc.mp hk).1)
            (by exact_mod_cast (mem_Ioc.mp hk).2)))
      _ = _ := by simp [Nat.card_Ioc, nsmul_eq_mul]
  unfold mangoldtPeriodicDiscrepancy
  exact ((norm_sub_le _ _).trans (add_le_add hsum hmain)).trans_eq (by ring)

private theorem phase_characters_eventually (hg : DirichletGRH) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ n →
      ∀ χ : DirichletCharacter ℂ q, ‖phaseTwistError χ n‖ ≤ A * √(n:ℝ) * log n ^ 2 := by
  obtain ⟨C,hC,hc⟩ := completeWeighted_of_grh_ordinary hg (ordinaryChebyshevSqrtEstimate_grh hg)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C+1/log 2,by positivity,?_⟩
  filter_upwards [hc] with n hh q hq hqn χ
  let : NeZero q := ⟨hq.ne'⟩
  have hn : 0 < n := hq.trans_le hqn
  have hp := hh χ.conductor (Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq)
    ((Nat.le_of_dvd hq χ.conductor_dvd_level).trans hqn)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have he : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    rw [← DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level,
      χ.changeLevel_primitiveCharacter]
  simp only [he] at hp
  have hs : 1 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ≤ n by omega))
  have hlog : log q * log n / log 2 ≤ (1/log 2)*√(n:ℝ)*log n^2 := by
    have hlq := log_le_log (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr hqn)
    calc
      _ ≤ log n * log n / log 2 := by gcongr
      _ = (1/log 2)*1*log n^2 := by ring
      _ ≤ _ := by gcongr
  unfold phaseTwistError
  rw [add_mul,add_mul,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mangoldtTwist χ.primitiveCharacter n) _).trans
    (add_le_add ((mangoldt_primitive_error χ hn).trans hlog) ?_)
  by_cases hχ : χ = 1 <;> simpa only [hχ, ite_true, ite_false] using hp

/-- The discrepancy of any bounded periodic weight has an absolute
square-root modulus cost, uniformly in both endpoints and the modulus.
The factor `1 + log h` also covers `h = 1`. -/
theorem mangoldt_periodic_discrepancy_grh (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ h n q : ℕ, 0 < n → n ≤ h → 0 < q → q ≤ h →
      ∀ f : ℕ → ℂ, Function.Periodic f q → (∀ k, ‖f k‖ ≤ 1) →
        ‖mangoldtPeriodicDiscrepancy q n f‖ ≤
          C * √((q : ℝ)*h) * (1 + log h)^2 := by
  obtain ⟨A,hA,hEv⟩ := phase_characters_eventually hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEv
  let C := A + 1/log 2 + (N:ℝ) + 1
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro h n q hn hnh hq hqh f hf hfn
  let : NeZero q := ⟨hq.ne'⟩
  let S := √((q : ℝ)*h)
  let L := 1+log h
  have hnhR : (n:ℝ) ≤ h := by exact_mod_cast hnh
  have hqhR : (q:ℝ) ≤ h := by exact_mod_cast hqh
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hhR : (1:ℝ) ≤ h := hnR.trans hnhR
  have hL : 1 ≤ L := by dsimp [L]; linarith [log_natCast_nonneg h]
  have hln := log_le_log (Nat.cast_pos.mpr hn) hnhR
  have hlq := log_le_log (Nat.cast_pos.mpr hq) hqhR
  have hS : 1 ≤ S := le_sqrt_of_sq_le (by simpa using one_le_mul_of_one_le_of_one_le hqR hhR)
  by_cases hGood : N ≤ n ∧ q ≤ n
  · have hφ : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hsn : √(q.totient:ℝ)*√(n:ℝ) ≤ S := by
      dsimp only [S]
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      gcongr
    have hlE : log (n:ℝ)^2 ≤ L^2 := by
      gcongr
      dsimp [L]
      linarith
    have hu := phase_unit_discrepancy_le f (fun k => (hf.map_mod_nat k).symm) hfn
      (by positivity) (hN n hGood.1 q hq hGood.2)
    have hnu := phase_noncoprime_mass_le hq hn f hfn
    have hsum : mangoldtPeriodicDiscrepancy q n f =
        ((∑ k ∈ (Ioc 0 n).filter (fun k => k.Coprime q), (vonMangoldt k : ℂ) * f k) -
          (n : ℂ) / q.totient * (∑ a ∈ phaseReducedResidues q, f a)) +
          ∑ k ∈ (Ioc 0 n).filter (fun k => ¬k.Coprime q), (vonMangoldt k : ℂ) * f k := by
      unfold mangoldtPeriodicDiscrepancy
      rw [← sum_filter_add_sum_filter_not (Ioc 0 n) (fun k => k.Coprime q)]
      ring
    rw [hsum]
    calc
      _ ≤ √(q.totient:ℝ)*(A*√(n:ℝ)*log n^2) + log q * log n / log 2 :=
        (norm_add_le _ _).trans (add_le_add hu hnu)
      _ ≤ A*S*L^2 + (1/log 2)*S*L^2 := by
        apply add_le_add
        · calc
            _ = A*(√(q.totient:ℝ)*√(n:ℝ))*log n^2 := by ring
            _ ≤ _ := by gcongr
        · calc
            _ = (1/log 2)*1*(log q*log n) := by ring
            _ ≤ _ := by
              have hq' : log (q:ℝ) ≤ L := by dsimp [L]; linarith
              have hn' : log (n:ℝ) ≤ L := by dsimp [L]; linarith
              rw [pow_two L]
              gcongr
      _ ≤ C*S*L^2 := by
        rw [← add_mul, ← add_mul]
        have hc : A + 1/log 2 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) N]
        gcongr
  · have hL' : 1+log (n:ℝ) ≤ L^2 := by
      refine (add_le_add_right hln 1).trans ?_
      simpa only [pow_two] using le_mul_of_one_le_right (zero_le_one.trans hL) hL
    have hns : (n:ℝ) ≤ ((N:ℝ)+1)*S := by
      by_cases hN' : N ≤ n
      · have hnq : n ≤ q := Nat.le_of_not_ge (fun hnq => hGood ⟨hN',hnq⟩)
        have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
        have hns' : (n:ℝ) ≤ S := by
          apply le_sqrt_of_sq_le
          rw [pow_two]
          gcongr
        have hN₀ : 1 ≤ (N:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
        exact hns'.trans (le_mul_of_one_le_left (zero_le_one.trans hS) hN₀)
      · have hnN : (n:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hN')
        exact hnN.trans ((by linarith : (N:ℝ) ≤ N+1).trans (le_mul_of_one_le_right (by positivity) hS))
    calc
      _ ≤ (n:ℝ)*(1+log n) := phase_discrepancy_trivial hq f hfn
      _ ≤ ((N:ℝ)+1)*S*L^2 := by gcongr
      _ ≤ C*S*L^2 := by
        have hc : (N:ℝ)+1 ≤ C := by dsimp [C]; linarith [div_pos (by norm_num : (0:ℝ)<1) h2]
        gcongr

end Goldbach
