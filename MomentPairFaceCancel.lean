module
public import MomentPairFubiniLight
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter Finset
open scoped SchwartzMap Topology

theorem modulation_pair_laplace {m : ℕ} (v y : Fin m → ℝ) (a b : Fin m) (x : ℝ) :
    coordinateModulation v y *
      Complex.exp (-((1 + Complex.I * (y a : ℂ)) + (1 + Complex.I * (y b : ℂ))) * (x : ℂ)) =
    Complex.exp ((-2*x : ℝ) : ℂ) * coordinateModulation
      (fun q => v q + (if q = a then x else 0) + (if q = b then x else 0)) y := by
  classical
  unfold coordinateModulation
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Finset.sum_add_distrib, mul_add, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  ring

/-- A pair Laplace block at two other coordinates preserves a vanishing
singleton face, with its two frequency integrations justified by Fubini. -/
theorem singleton_face_pair_laplace_zero {m : ℕ}
    (W : 𝓢((Fin m → ℝ), ℂ)) (i a b : Fin m)
    (hia : i ≠ a) (hib : i ≠ b)
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0)
    (v : Fin m → ℝ) (hv : ∀ q, 0 ≤ v q) (hvi : v i = 0) :
    (∫ x : ℝ in Set.Ioi 0, ∫ y,
      lightPairLaplaceIntegrand (shiftedFrequencyWeight (frequencyWeighted W i) v) a b y x) = 0 := by
  have h1 := singleton_face_mul_other W i a hia hzero
  have h2 := singleton_face_mul_other (frequencyWeighted W a) i b hib h1
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  let u : Fin m → ℝ := fun q => v q + (if q = a then x else 0) + (if q = b then x else 0)
  have hu : ∀ q, 0 ≤ u q := by
    intro q
    dsimp [u]
    have ha : 0 ≤ (if q = a then x else 0) := by split_ifs <;> positivity
    have hb : 0 ≤ (if q = b then x else 0) := by split_ifs <;> positivity
    linarith [hv q]
  have hui : u i = 0 := by simp [u, hia, hib, hvi]
  have hz := h2 u hu hui
  calc
    _ = Complex.exp ((-2*x : ℝ) : ℂ) *
        ∫ y, (coordinateModulation u y * frequencyWeighted (frequencyWeighted W a) b y) *
          (1 + Complex.I * (y i : ℂ)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      simp only [lightPairLaplaceIntegrand, shiftedFrequencyWeight_apply, frequencyWeighted_apply]
      have hp := modulation_pair_laplace v y a b x
      dsimp [u]
      linear_combination ((1 + Complex.I * (y i : ℂ)) *
        (1 + Complex.I * (y a : ℂ)) * (1 + Complex.I * (y b : ℂ)) * W y) * hp
    _ = 0 := by rw [hz, mul_zero]

theorem pair_laplace_reciprocal (s t : ℝ) :
    (∫ x : ℝ in Set.Ioi 0,
      Complex.exp (-((1 + Complex.I * (s : ℂ)) + (1 + Complex.I * (t : ℂ))) * (x : ℂ))) =
      (((1 + Complex.I * (s : ℂ)) + (1 + Complex.I * (t : ℂ)))⁻¹) := by
  have h : (-((1 + Complex.I * (s : ℂ)) + (1 + Complex.I * (t : ℂ)))).re < 0 := by simp
  have he := integral_exp_mul_complex_Ioi h 0
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div] using he

/-- The actual rational pair kernel preserves the singleton cancellation. -/
theorem singleton_face_pair_kernel_zero {m : ℕ}
    (W : 𝓢((Fin m → ℝ), ℂ)) (i a b : Fin m)
    (hia : i ≠ a) (hib : i ≠ b)
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0)
    (v : Fin m → ℝ) (hv : ∀ q, 0 ≤ v q) (hvi : v i = 0) :
    (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ)) *
      (((1 + Complex.I * (y a : ℂ)) * (1 + Complex.I * (y b : ℂ))) /
       ((1 + Complex.I * (y a : ℂ)) + (1 + Complex.I * (y b : ℂ))))) = 0 := by
  have hz := singleton_face_pair_laplace_zero W i a b hia hib hzero v hv hvi
  rw [← lightPairLaplace_fourier_swap] at hz
  have he : (∫ y, ∫ x : ℝ in Set.Ioi 0,
      lightPairLaplaceIntegrand (shiftedFrequencyWeight (frequencyWeighted W i) v) a b y x) =
    (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ)) *
      (((1 + Complex.I * (y a : ℂ)) * (1 + Complex.I * (y b : ℂ))) /
       ((1 + Complex.I * (y a : ℂ)) + (1 + Complex.I * (y b : ℂ))))) := by
    apply integral_congr_ae
    filter_upwards with y
    simp only [lightPairLaplaceIntegrand, shiftedFrequencyWeight_apply, frequencyWeighted_apply]
    rw [integral_const_mul, integral_const_mul, pair_laplace_reciprocal]
    ring
  rwa [he] at hz

#print axioms singleton_face_pair_kernel_zero

#print axioms singleton_face_pair_laplace_zero

#print axioms modulation_pair_laplace
end PrimeShifts
