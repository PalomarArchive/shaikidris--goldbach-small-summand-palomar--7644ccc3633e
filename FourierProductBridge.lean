module
public import EulerProductUniform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section

namespace PrimeShifts

open Filter MeasureTheory

/-- Uniform evaluation of a family of Euler products from uniform bounds on
the sum of factor differences and the sum of deviations from one. The bound
does not assume that any factor is nonzero. -/
theorem uniform_euler_product_bound
    {T : Type*} (f g : T → ℕ → ℂ) (F G : T → ℂ) (U V : T → ℝ)
    (δ C : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ t, HasProd (f t) (F t))
    (hg : ∀ t, HasProd (g t) (G t))
    (hu : ∀ t, HasSum (fun i => ‖f t i - g t i‖) (U t))
    (hv : ∀ t, HasSum (fun i => ‖f t i - 1‖ + ‖g t i - 1‖) (V t))
    (hU : ∀ t, U t ≤ δ) (hV : ∀ t, V t ≤ C) :
    ∀ t, ‖F t - G t‖ ≤ δ * Real.exp C := by
  intro t
  refine (norm_hasProd_sub_hasProd_le_exp (f t) (g t) (F t) (G t) (U t) (V t)
    (hf t) (hg t) (hu t) (hv t)).trans ?_
  exact mul_le_mul (hU t) (Real.exp_le_exp.mpr (hV t))
    (Real.exp_pos _).le hδ

/-- Transfer a pointwise Euler-product error through an absolutely
integrable Fourier kernel. -/
theorem norm_integral_product_error
    {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (A : T → ℂ) (W : T → ℝ) (δ : ℝ)
    (hW : Integrable W μ)
    (hbound : ∀ᵐ t ∂μ, ‖A t‖ ≤ δ * W t) :
    ‖∫ t, A t ∂μ‖ ≤ δ * ∫ t, W t ∂μ := by
  calc
    ‖∫ t, A t ∂μ‖ ≤ ∫ t, δ * W t ∂μ :=
      norm_integral_le_of_norm_le (hW.const_mul δ) hbound
    _ = δ * ∫ t, W t ∂μ := by rw [integral_const_mul]


/-- Combine the uniform product comparison with Fourier integration.
The product identities and the kernel envelope are explicit inputs. -/
theorem uniform_euler_product_integral_bound
    {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (f g : T → ℕ → ℂ) (F G K : T → ℂ) (W U V : T → ℝ)
    (δ C : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ t, HasProd (f t) (F t)) (hg : ∀ t, HasProd (g t) (G t))
    (hu : ∀ t, HasSum (fun i => ‖f t i - g t i‖) (U t))
    (hv : ∀ t, HasSum (fun i => ‖f t i - 1‖ + ‖g t i - 1‖) (V t))
    (hU : ∀ t, U t ≤ δ) (hV : ∀ t, V t ≤ C)
    (hW : Integrable W μ) (hK : ∀ᵐ t ∂μ, ‖K t‖ ≤ W t) :
    ‖∫ t, K t * (F t - G t) ∂μ‖ ≤
      (δ * Real.exp C) * ∫ t, W t ∂μ := by
  apply norm_integral_product_error μ (fun t => K t * (F t - G t)) W (δ * Real.exp C) hW
  filter_upwards [hK] with t ht
  rw [norm_mul]
  have hp := uniform_euler_product_bound f g F G U V δ C hδ hf hg hu hv hU hV t
  have hWnonneg := (norm_nonneg (K t)).trans ht
  calc
    _ ≤ W t * (δ * Real.exp C) := mul_le_mul ht hp (norm_nonneg _) hWnonneg
    _ = _ := mul_comm _ _

#print axioms uniform_euler_product_integral_bound
#print axioms uniform_euler_product_bound
#print axioms norm_integral_product_error

end PrimeShifts
