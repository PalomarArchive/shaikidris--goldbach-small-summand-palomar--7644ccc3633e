module
public import MomentConditionedMixedUnified
public import ConditionedWeightedTransfer
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The all-marker saving follows from an ordinary pair-saving of order
`2+j+k`; the extra card power is harmless, including on empty lists. -/
theorem conditioned_marked_saving_of_pair_saving
    (j k : ℕ) (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ)
    (hY : ∀ᶠ L : ℝ in atTop, 0 ≤ Y L)
    (hpair : Tendsto (fun L : ℝ => ((J L).card:ℝ)^((1+1)+(j+k)) *
      conditionedProgressionError ((1+1)+(j+k)) ((N L)^2) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => ((J L).card:ℝ)^(j+k+1) *
      conditionedMarkedProgressionError ((1+1)+(j+k)) ((N L)^4) (P L) (Y L) L) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ hpair
  filter_upwards [hY] with L hYL
  have he := conditioned_progression_error_nonneg ((1+1)+(j+k)) ((N L)^2) (P L) (Y L) L hYL
  have heq : conditionedMarkedProgressionError ((1+1)+(j+k)) ((N L)^4) (P L) (Y L) L =
      conditionedProgressionError ((1+1)+(j+k)) ((N L)^2) (P L) (Y L) L := by
    simp only [conditionedMarkedProgressionError, conditionedProgressionError, ← pow_two, ← pow_mul]
    norm_num
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) he)]
  apply mul_le_mul_of_nonneg_right _ he
  by_cases hn : (J L).card = 0
  · simp [hn]
  · have hp : (0:ℝ) < (J L).card := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h1 : (1:ℝ) ≤ (J L).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact pow_le_pow_right₀ h1 (by omega)

#print axioms conditioned_marked_saving_of_pair_saving
end PrimeShifts
