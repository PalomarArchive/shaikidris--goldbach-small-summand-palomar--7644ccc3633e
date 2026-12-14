module
public import EulerGlobalFrequency
@[expose] public section
namespace PrimeShifts
open Finset

/-- Singular series has a uniform good-prime bound times the explicit
exceptional-prime Mertens bound, with no division by singular factors. -/
theorem singularSeries_explicit_bound (m : ℕ) :
    ∃ U C : ℝ, 0 < U ∧ 0 ≤ C ∧ ∀ (h : Fin m → ℤ) (D : ℤ) (K : ℕ),
      1 ≤ D → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) → 2 ≤ K →
      ‖∏' p : ℕ, singularPrimeFactor m h p‖ ≤
        U * Real.exp (6 * (2 : ℝ)^m *
          (Real.log (Real.log K) + C +
           (((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K) / Real.log K)) := by
  classical
  obtain ⟨U, hU, hu⟩ := goodPrime_tprod_norm_uniform m
  obtain ⟨C, hC, hc⟩ := paperDiscriminant_exceptional_sums m
  refine ⟨U,C,hU,hC,?_⟩
  intro h D K hD hh hbound hK
  let P := (paperDiscriminant h).natAbs.primeFactors
  have hp (p : ℕ) (hpP : p ∈ P) : 2 ≤ (p : ℝ) := by
    have hpprime := (Nat.mem_primeFactors.mp hpP).1
    exact_mod_cast hpprime.two_le
  have hg := hu h (fun _ => 0) hh (by simp)
  have he := paper_exceptional_product_bound m h (fun _ => 0) P hp (by simp)
  have hs := (hc h D K hD hbound hK).1
  have hfac : (0:ℝ) ≤ 6 * (2:ℝ)^m := by positivity
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hfac)
  rw [← paperPrimeFactor_zero_eq_singular, paperPrimeFactor_tprod_split m h (fun _ => 0) hh (by simp), norm_mul]
  exact (mul_le_mul hg he (norm_nonneg _) hU.le).trans (mul_le_mul_of_nonneg_left hexp hU.le)

/-- Polylogarithmic singular-series bound for shifts of size at most exp L. -/
theorem singularSeries_polylog (m : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ᶠ L : ℝ in Filter.atTop,
      ∀ (h : Fin m → ℤ) (D : ℤ), 1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      ‖∏' p : ℕ, singularPrimeFactor m h p‖ ≤ C * (Real.log L)^N := by
  classical
  obtain ⟨U, C₀, hU, hC₀, hbnd⟩ := singularSeries_explicit_bound m
  let a : ℝ := 6 * (2 : ℝ)^m
  let b : ℝ := (((m+1)^2 : ℕ) : ℝ)
  let r : ℝ := 1 + C₀ + 2*b
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let N : ℕ := ⌈a⌉₊
  refine ⟨U * Real.exp (a*r), N, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 4 (Real.exp 1))] with L hlarge
  intro h D hD hDexp hshift hshiftD
  have hL : 4 ≤ L := le_trans (le_max_left _ _) hlarge
  have hLpos : 0 < L := by linarith
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast (show (0 : ℤ) < D by omega)
  have hDlog : Real.log (2 * (D : ℝ)) ≤ 2*L := by
    have hh := Real.log_le_log hDpos hDexp
    rw [Real.log_exp] at hh
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hDpos)]
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hlarge)
  let K : ℕ := ⌈L⌉₊
  have hLK : L ≤ (K : ℝ) := Nat.le_ceil L
  have hKupper : (K : ℝ) ≤ 2*L := by
    have hh := Nat.ceil_lt_add_one hLpos.le
    change (K : ℝ) < L+1 at hh
    linarith
  have hK2 : 2 ≤ K := by exact_mod_cast (show (2:ℝ) ≤ K by linarith)
  have hlogK : 1 ≤ Real.log K := hlogL.trans (Real.log_le_log hLpos hLK)
  have hlogKupper : Real.log K ≤ 2 * Real.log L := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<K) hKupper
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hLpos)] at hh
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  let Tail : ℝ := b * Real.log (2 * (D:ℝ)) / K
  let R : ℝ := Real.log (Real.log K) + C₀ + Tail / Real.log K
  let W : ℝ := Real.log K * (Real.log (Real.log K) + C₀) + Tail
  have htail : Tail ≤ 2*b := by
    dsimp [Tail]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<K)).2
    nlinarith [mul_le_mul_of_nonneg_left hDlog hb, mul_le_mul_of_nonneg_left hLK hb]
  have hloglog : Real.log (Real.log K) ≤ Real.log (Real.log L)+1 := by
    have hh := Real.log_le_log (by linarith : (0:ℝ) < Real.log K) hlogKupper
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : Real.log L ≠ 0)] at hh
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have htaildiv : Tail / Real.log K ≤ 2*b := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log K)).2
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hlogK)]
  have hR : R ≤ Real.log (Real.log L) + r := by dsimp [R, r]; linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hN : a ≤ (N : ℝ) := Nat.le_ceil a
  have hsum := hbnd h D K hD hshift hshiftD hK2
  change ‖∏' p : ℕ, singularPrimeFactor m h p‖ ≤ U * Real.exp (a*R) at hsum
  apply hsum.trans
  have hreassoc : U * Real.exp (a*r) * (Real.log L)^N =
      U * (Real.exp (a*r) * (Real.log L)^N) := by ring
  rw [hreassoc]
  apply mul_le_mul_of_nonneg_left _ hU.le
  calc
    Real.exp (a*R) ≤ Real.exp (a*(Real.log (Real.log L)+r)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR ha)
    _ = Real.exp (a*r) * (Real.log L)^a := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log L), ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (a*r) * (Real.log L)^N := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hlogL hN

#print axioms singularSeries_polylog

#print axioms singularSeries_explicit_bound
end PrimeShifts
