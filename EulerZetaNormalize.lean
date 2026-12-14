module
public import EulerZetaPole
@[expose] public section

namespace PrimeShifts
open Finset

/-- Inversion preserves a linear deviation estimate in a half-unit disk
around one. -/
theorem inverse_sub_one_bound (z : ℂ) (hz : ‖z - 1‖ ≤ 1 / 2) :
    ‖z⁻¹ - 1‖ ≤ 2 * ‖z - 1‖ := by
  have hl : (1 / 2 : ℝ) ≤ ‖z‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) z
    simp only [norm_one] at hh
    rw [norm_sub_rev] at hh
    linarith
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖z‖ ≠ 0)
  have hid : z⁻¹ - 1 = (1 - z) / z := by field_simp
  rw [hid, norm_div, norm_sub_rev]
  have hd := div_le_div_of_nonneg_left (norm_nonneg (z - 1)) (by norm_num : (0 : ℝ) < 1 / 2) hl
  convert hd using 1
  ring

/-- A finite product of normalized zeta factors and their inverses has a
uniform explicit linear error near the pole, with zero excluded. -/
theorem normalized_zeta_family_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℂ) (P : ι → Prop) [DecidablePred P]
    (r C δ : ℝ) (_hr : 0 < r) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hδr : δ < r) (hsmall : C * δ ≤ 1 / 2)
    (hpole : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r → ‖w * riemannZeta (1 + w) - 1‖ ≤ C * ‖w‖)
    (hz : ∀ i ∈ S, z i ≠ 0 ∧ ‖z i‖ ≤ δ) :
    ‖(∏ i ∈ S, if P i then z i * riemannZeta (1 + z i)
      else (z i * riemannZeta (1 + z i))⁻¹) - 1‖ ≤
      (S.card * (2 * C * δ)) * Real.exp (S.card * (2 * C * δ)) := by
  classical
  let f : ι → ℂ := fun i => if P i then z i * riemannZeta (1 + z i)
    else (z i * riemannZeta (1 + z i))⁻¹
  have hdev (i : ι) (hi : i ∈ S) : ‖f i - 1‖ ≤ 2 * C * δ := by
    have hi' := hz i hi
    have hp := hpole (z i) hi'.1 (lt_of_le_of_lt hi'.2 hδr)
    have hlin : ‖z i * riemannZeta (1 + z i) - 1‖ ≤ C * δ :=
      hp.trans (mul_le_mul_of_nonneg_left hi'.2 hC)
    have hn : 0 ≤ C * δ := mul_nonneg hC hδ
    by_cases hP : P i
    · dsimp [f]
      simp only [hP, ↓reduceIte]
      linarith
    · dsimp [f]
      simp only [hP, ↓reduceIte]
      have hinv := inverse_sub_one_bound (z i * riemannZeta (1 + z i)) (hlin.trans hsmall)
      linarith
  have hsum : (∑ i ∈ S, ‖f i - 1‖) ≤ S.card * (2 * C * δ) := by
    calc
      _ ≤ ∑ _i ∈ S, (2 * C * δ) := Finset.sum_le_sum hdev
      _ = _ := by simp
  have hsum0 : 0 ≤ ∑ i ∈ S, ‖f i - 1‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hupper : 0 ≤ (S.card : ℝ) * (2 * C * δ) := by positivity
  have hb := norm_prod_sub_prod_le_exp S f (fun _ => 1)
  simp only [Finset.prod_const_one, sub_self, norm_zero, add_zero] at hb
  exact hb.trans (mul_le_mul hsum (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le hupper)

/-- The pole bound supplies constants valid for every finite normalization
family. -/
theorem normalized_zeta_family_uniform {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (z : ι → ℂ) (δ : ℝ),
      0 ≤ δ → δ < r → C * δ ≤ 1 / 2 →
      (∀ i ∈ S, z i ≠ 0 ∧ ‖z i‖ ≤ δ) →
      ‖(∏ i ∈ S, if P i then z i * riemannZeta (1 + z i)
        else (z i * riemannZeta (1 + z i))⁻¹) - 1‖ ≤
        (S.card * (2 * C * δ)) * Real.exp (S.card * (2 * C * δ)) := by
  obtain ⟨r, C, hr, hC, hpole⟩ := zeta_normalized_pole_uniform
  exact ⟨r, C, hr, hC, fun z δ hδ hδr hsmall hz =>
    normalized_zeta_family_bound S z P r C δ hr hC hδ hδr hsmall hpole hz⟩

#print axioms normalized_zeta_family_uniform
#print axioms inverse_sub_one_bound
#print axioms normalized_zeta_family_bound
end PrimeShifts
