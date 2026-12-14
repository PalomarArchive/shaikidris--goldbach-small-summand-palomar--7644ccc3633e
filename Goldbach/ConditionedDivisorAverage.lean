module
public import Goldbach.ConditionedTupleDensity
@[expose] public section
namespace GoldbachEvenClasses
open Finset
open PrimeShifts

/-- The actual finite real-weighted divisor average differs from the
integer-density sum by at most 4W/Y times the total absolute weight. -/
theorem conditioned_integer_divisor_average_error {m : ℕ} (X Y W b : ℕ)
    (h : Fin m → ℤ) (T : Finset (Fin m → ℕ)) (F : (Fin m → ℕ) → ℝ)
    (hW : 0 < W) (hb : b < W) (hY : 2*W ≤ Y)
    (hT : ∀ d ∈ T, 0 < correlationModulus d ∧ (correlationModulus d).Coprime W) :
    let P := (Finset.Ioc X (X+Y)).filter (fun n => n % W = b)
    |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible h d n), F d) / (P.card:ℝ) -
      ∑ d ∈ T, F d * (integerTupleDensity h d:ℝ)| ≤
      (4*(W:ℝ)/(Y:ℝ)) * ∑ d ∈ T, |F d| := by
  classical
  intro P
  have hrewrite : (∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible h d n), F d) =
      ∑ d ∈ T, F d * ((P.filter (correlationCompatible h d)).card:ℝ) := by
    calc
      _ = ∑ n ∈ P, ∑ d ∈ T, if correlationCompatible h d n then F d else 0 := by
        simp only [Finset.sum_filter]
      _ = ∑ d ∈ T, ∑ n ∈ P, if correlationCompatible h d n then F d else 0 := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_filter]
        simp [mul_comm]
  have hfilter (d : Fin m → ℕ) : P.filter (correlationCompatible h d) =
      (Finset.Ioc X (X+Y)).filter (fun n => correlationCompatible h d n ∧ n % W = b) := by
    ext n
    simp [P, and_assoc, and_comm, and_left_comm]
  rw [hrewrite, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ T, |F d * ((P.filter (correlationCompatible h d)).card:ℝ) / (P.card:ℝ) -
      F d * (integerTupleDensity h d:ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ T, |F d| * (4*(W:ℝ)/(Y:ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hh := conditioned_integer_tuple_density_error X Y W b h d
        (hT d hd).1 hW (hT d hd).2 hb hY
      have hr : |(((Finset.Ioc X (X+Y)).filter (fun n => correlationCompatible h d n ∧ n % W = b)).card:ℝ) /
          (((Finset.Ioc X (X+Y)).filter (fun n => n % W = b)).card:ℝ) - (integerTupleDensity h d:ℝ)| ≤
            4*(W:ℝ)/(Y:ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hh
        simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
          Rat.cast_mul, Rat.cast_ofNat] using hc
      rw [show F d * ((P.filter (correlationCompatible h d)).card:ℝ) / (P.card:ℝ) -
          F d * (integerTupleDensity h d:ℝ) = F d *
            (((P.filter (correlationCompatible h d)).card:ℝ) / (P.card:ℝ) - (integerTupleDensity h d:ℝ)) by ring,
        abs_mul, hfilter]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
    _ = (4*(W:ℝ)/(Y:ℝ)) * ∑ d ∈ T, |F d| := by rw [← Finset.sum_mul]; ring

#print axioms conditioned_integer_divisor_average_error
end GoldbachEvenClasses
