module
public import Goldbach.ConditionedIntegerCounting
@[expose] public section
namespace GoldbachEvenClasses
open Finset
open PrimeShifts

/-- Compatible sources determine one residue modulo the tuple LCM. -/
theorem compatible_sources_modEq {m : ℕ} {h : Fin m → ℤ} {d : Fin m → ℕ}
    {a b : ℕ} (ha : correlationCompatible h d a) (hb : correlationCompatible h d b) :
    a ≡ b [MOD correlationModulus d] := by
  have hd : (correlationModulus d : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
    let k := ((b : ℤ) - (a : ℤ)).natAbs
    have hk : correlationModulus d ∣ k := by
      apply Finset.lcm_dvd
      intro i _
      have hsub := dvd_sub (hb i) (ha i)
      have hs : (d i : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
        convert hsub using 1
        ring
      exact Int.natCast_dvd.mp hs
    exact (Int.natCast_dvd).mpr hk
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)

/-- Integer-source density is 1/q for a compatible tuple, zero otherwise. -/
noncomputable def integerTupleDensity {m : ℕ} (h : Fin m → ℤ) (d : Fin m → ℕ) : ℚ := by
  classical
  exact if ∃ a : ℕ, a < correlationModulus d ∧ correlationCompatible h d a
    then 1/(correlationModulus d:ℚ) else 0

/-- The class-normalized count for any divisor tuple is within 4W/Y of its
integer-source density. Incompatible tuples have zero count and density. -/
theorem conditioned_integer_tuple_density_error {m : ℕ} (X Y W b : ℕ)
    (h : Fin m → ℤ) (d : Fin m → ℕ)
    (hq : 0 < correlationModulus d) (hW : 0 < W)
    (hc : (correlationModulus d).Coprime W) (hb : b < W) (hY : 2*W ≤ Y) :
    |(((Finset.Ioc X (X+Y)).filter (fun n => correlationCompatible h d n ∧ n % W = b)).card:ℚ) /
      (((Finset.Ioc X (X+Y)).filter (fun n => n % W = b)).card:ℚ) - integerTupleDensity h d| ≤
        4*(W:ℚ)/(Y:ℚ) := by
  classical
  let q := correlationModulus d
  by_cases hex : ∃ a : ℕ, a < q ∧ correlationCompatible h d a
  · obtain ⟨a,ha,hcomp⟩ := hex
    have hfilter : (Finset.Ioc X (X+Y)).filter (fun n => correlationCompatible h d n ∧ n % W = b) =
        (Finset.Ioc X (X+Y)).filter (fun n => n % q = a ∧ n % W = b) := by
      ext n
      simp only [Finset.mem_filter]
      apply and_congr_right
      intro _
      apply and_congr_left
      intro _
      constructor
      · intro hn
        have hh := compatible_sources_modEq hn hcomp
        change n % q = a % q at hh
        simpa [Nat.mod_eq_of_lt ha] using hh
      · intro hn
        have hh : n ≡ a [MOD q] := by
          change n % q = a % q
          simpa [Nat.mod_eq_of_lt ha] using hn
        exact (correlationCompatible_modEq h d hh).mpr hcomp
    rw [hfilter,integerTupleDensity, ite_eq_left ⟨a,ha,hcomp⟩]
    exact conditioned_interval_density_error X Y q W a b hq hW hc ha hb hY
  · have hempty : (Finset.Ioc X (X+Y)).filter (fun n => correlationCompatible h d n ∧ n % W = b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hcomp := (Finset.mem_filter.mp hn).2.1
      have hmod : n % q ≡ n [MOD q] := Nat.mod_modEq n q
      exact hex ⟨n % q, Nat.mod_lt _ hq, (correlationCompatible_modEq h d hmod).mpr hcomp⟩
    rw [hempty,integerTupleDensity, ite_eq_right hex]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    positivity

/-- Summing tuple errors gives the finite weighted replacement bound. -/
theorem conditioned_integer_weighted_error {m : ℕ} (X Y W b : ℕ)
    (h : Fin m → ℤ) (T : Finset (Fin m → ℕ)) (F : (Fin m → ℕ) → ℚ)
    (hW : 0 < W) (hb : b < W) (hY : 2*W ≤ Y)
    (hT : ∀ d ∈ T, 0 < correlationModulus d ∧ (correlationModulus d).Coprime W) :
    |∑ d ∈ T, F d *
      ((((Finset.Ioc X (X+Y)).filter (fun n => correlationCompatible h d n ∧ n % W = b)).card:ℚ) /
        (((Finset.Ioc X (X+Y)).filter (fun n => n % W = b)).card:ℚ) - integerTupleDensity h d)| ≤
      (4*(W:ℚ)/(Y:ℚ)) * ∑ d ∈ T, |F d| := by
  classical
  calc
    _ ≤ ∑ d ∈ T, |F d *
      ((((Finset.Ioc X (X+Y)).filter (fun n => correlationCompatible h d n ∧ n % W = b)).card:ℚ) /
        (((Finset.Ioc X (X+Y)).filter (fun n => n % W = b)).card:ℚ) - integerTupleDensity h d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ T, |F d| * (4*(W:ℚ)/(Y:ℚ)) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (conditioned_integer_tuple_density_error X Y W b h d (hT d hd).1 hW (hT d hd).2 hb hY)
        (abs_nonneg _)
    _ = (4*(W:ℚ)/(Y:ℚ)) * ∑ d ∈ T, |F d| := by rw [← Finset.sum_mul]; ring

#print axioms compatible_sources_modEq
#print axioms conditioned_integer_tuple_density_error
#print axioms conditioned_integer_weighted_error
end GoldbachEvenClasses
