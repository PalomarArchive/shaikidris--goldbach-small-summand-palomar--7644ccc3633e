module
public import CorrelationSchwartzTail
@[expose] public section

namespace PrimeShifts
open Finset

/-- On a fixed Fourier line, the norm of an individual divisor term is
independent of the imaginary frequencies. -/
theorem divisorFourierTerm_norm_fourierLine {m : ℕ} (h : Fin m → ℤ)
    (d : Fin m → ℕ) (L : ℝ) (_hL : 0 < L) (y : Fin m → ℝ) :
    ‖divisorFourierTerm h (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d‖ =
      ‖divisorFourierTerm h (fun _ => (1:ℂ)/(L:ℂ)) d‖ := by
  classical
  by_cases hz : ∃ i, d i = 0
  · obtain ⟨i, hi⟩ := hz
    have hzero (s : Fin m → ℂ) : divisorFourierTerm h s d = 0 := by
      unfold divisorFourierTerm
      have hp : (∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
          ((d i : ℂ)^(-s i))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi]
      rw [hp, zero_mul]
    simp [hzero]
  · have hd (i : Fin m) : 0 < d i := Nat.pos_of_ne_zero (by
      intro hi; exact hz ⟨i, hi⟩)
    unfold divisorFourierTerm
    simp only [norm_mul, Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    have hdi : (0:ℝ) < d i := by exact_mod_cast hd i
    change ‖((d i : ℝ) : ℂ) ^ (-( (1+Complex.I*(y i:ℂ))/(L:ℂ)))‖ =
      ‖((d i : ℝ) : ℂ) ^ (-((1:ℂ)/(L:ℂ)))‖
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hdi, Complex.norm_cpow_eq_rpow_re_of_pos hdi]
    congr 1
    simp only [Complex.neg_re, Complex.div_ofReal_re, Complex.add_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self, add_zero]

/-- Each divisor term varies continuously with the Fourier frequencies. -/
theorem divisorFourierTerm_continuous_fourierLine {m : ℕ} (h : Fin m → ℤ)
    (d : Fin m → ℕ) (L : ℝ) :
    Continuous (fun y : Fin m → ℝ => divisorFourierTerm h
      (fun i => (1+Complex.I*(y i:ℂ))/(L:ℂ)) d) := by
  classical
  by_cases hz : ∃ i, d i = 0
  · obtain ⟨i, hi⟩ := hz
    have hzero (s : Fin m → ℂ) : divisorFourierTerm h s d = 0 := by
      unfold divisorFourierTerm
      have hp : (∏ i : Fin m, ((ArithmeticFunction.moebius (d i) : ℤ) : ℂ) *
          ((d i : ℂ)^(-s i))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi]
      rw [hp, zero_mul]
    simpa only [hzero] using (continuous_const : Continuous (fun _ : Fin m → ℝ => (0:ℂ)))
  · have hd (i : Fin m) : (d i : ℂ) ≠ 0 := by
      exact_mod_cast (show d i ≠ 0 by intro hi; exact hz ⟨i, hi⟩)
    unfold divisorFourierTerm
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro i hi
    apply Continuous.mul continuous_const
    apply (continuous_const_cpow' (hd i)).comp
    fun_prop

#print axioms divisorFourierTerm_continuous_fourierLine
#print axioms divisorFourierTerm_norm_fourierLine
end PrimeShifts
