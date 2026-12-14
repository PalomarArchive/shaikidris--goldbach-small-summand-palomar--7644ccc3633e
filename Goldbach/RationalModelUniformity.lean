module
public import GoldbachMangoldtUniformity
public import Goldbach.RationalArcEnergy

@[expose] public section

/-! # A sufficient rational-phase estimate for the short von Mangoldt weight -/

namespace Goldbach
open Finset Filter Real

/-- The primorial is held fixed as h tends to infinity, so each of
the two nonnegative weights is eventually at most log h. -/
theorem model_square_mass_log {h w : ℕ}
    (hw : (primorial w:ℝ)/Nat.totient (primorial w) ≤ log h) :
    ∑ j ∈ Icc (1:ℤ) h, (mangoldtModelError h w j)^2 ≤ (h:ℝ) * log h ^ 2 := by
  let K := (primorial w:ℝ)/Nat.totient (primorial w)
  have hk : 0 ≤ K := by unfold K; positivity
  have hl := hk.trans hw
  refine (sum_le_sum (g := fun _ => log h ^ 2) ?_).trans_eq ?_
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    have hpos : 0 < j.toNat := by omega
    have hle : j.toNat ≤ h := by omega
    have h₀ := @ArithmeticFunction.vonMangoldt_nonneg j.toNat
    have h₁ : ArithmeticFunction.vonMangoldt j.toNat ≤ log h :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle))
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    simp only [mangoldtModelError,ite_eq_left (And.intro hj₁ hj₂)]
    change |ArithmeticFunction.vonMangoldt j.toNat - (if _ then K else 0)| ≤ log h
    split <;> rw [abs_le] <;> constructor <;> linarith
  rw [sum_const,nsmul_eq_mul,show (Icc (1:ℤ) h).card = h by simp [Int.card_Icc]]

/-- The power of w in the energy can be kept independent of the
threshold in h, since the model fixes w first. The integer cutoff w−1
matches the product over primes strictly below w. -/
theorem mangoldtModelU2Uniformity_of_rational_phases {A : ℝ} (hA : 0 ≤ A)
    (harc : ∀ w : ℕ, 4 ≤ w → ∀ᶠ h : ℕ in atTop,
      RationalPhaseBound h (w-1) (2*h+1) (mangoldtModelError h w) A
        ((h:ℝ)/(log h)^2)) :
    MangoldtModelU2Uniformity := by
  refine ⟨1/4,1+32*A,by norm_num,by positivity,?_⟩
  intro w hw
  let K := (primorial w:ℝ) / Nat.totient (primorial w)
  have hlog : Tendsto (fun h : ℕ => log (h:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [harc w hw,hlog.eventually_ge_atTop K,
    hlog.eventually_ge_atTop (w:ℝ)] with h he hK hl
  have hw₀ : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hw₄ : (4:ℝ) ≤ w := by exact_mod_cast hw
  have hl₀ := hw₀.trans_le hl
  have hd : 4*(w:ℝ) ≤ (log h)^2 := by nlinarith
  have hf (i : ℤ) (hi : i ∉ Icc (1:ℤ) h) : mangoldtModelError h w i = 0 := by
    simp only [mangoldtModelError,ite_eq_right (show ¬(1 ≤ i ∧ i ≤ (h:ℤ))
      from fun h' => hi (mem_Icc.mpr h'))]
  have ht := autocorr_energy_of_rational_phase_bound (2*h+1) (by omega : 0 < w-1)
    (Nat.lt_succ_self _) _ hf hA he
  have hm : 4*((h:ℝ)/log h^2)^2 * (∑ j ∈ Icc (1:ℤ) h,(mangoldtModelError h w j)^2)
      ≤ (h:ℝ)^3/w := by
    refine (mul_le_mul_of_nonneg_left (model_square_mass_log hK) (by positivity :
      0 ≤ 4*((h:ℝ)/log h^2)^2)).trans ?_
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hd (pow_nonneg (Nat.cast_nonneg h) 3)]
  have hh : 16*A*(h:ℝ)^3/((w-1:ℕ):ℝ) ≤ 32*A*(h:ℝ)^3/w := by
    have h₁ : 0 < ((w-1:ℕ):ℝ) := by exact_mod_cast (show 0 < w-1 by omega)
    have h₂ : (w:ℝ) ≤ 2*((w-1:ℕ):ℝ) := by exact_mod_cast (show w ≤ 2*(w-1) by omega)
    rw [div_le_div_iff₀ h₁ hw₀]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 16*A*(h:ℝ)^3)]
  have heq : ((w:ℝ)^(-(1/4):ℝ))^4 = 1/(w:ℝ) := by
    rw [← rpow_mul_natCast hw₀.le, show (-(1/4):ℝ)*(↑(4:ℕ):ℝ) = -1 by norm_num,
      rpow_neg hw₀.le,rpow_one,one_div]
  refine (ht.trans (add_le_add hm hh)).trans ?_
  calc
    _ = (1+32*A)*(h:ℝ)^3*((w:ℝ)^(-(1/4):ℝ))^4 := by rw [heq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_left (by positivity)) 4) (by positivity)

end Goldbach
