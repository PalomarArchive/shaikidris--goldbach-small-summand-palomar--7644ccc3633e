module
public import PrimeWindowPrimitive
public import PrimeWindowPowers
public import PrimeUniformResidueGRH
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # Prime windows on individual reduced residue classes -/

namespace PrimeShifts
open Finset Real
open scoped Classical

theorem window_all_mangoldt_grh (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ} {l r H : ℕ}, PrimeWindowGrid X l r H →
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ X →
        (∑ n ∈ Ioc l r, ‖windowCenteredTwist χ (n+H) - windowCenteredTwist χ n‖^2) ≤
          C * windowCost X l r H := by
  obtain ⟨A,hA,h⟩ := window_primitive_mangoldt_grh hg
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2*A+2*(4/log 2)^2,by positivity,?_⟩
  intro X l r H g q inst χ hq
  have hx := g.large
  have hX : 0 < X := by linarith
  have hL := g.log_large
  let ψ := χ.primitiveCharacter
  have hd := χ.conductor_dvd_level
  let : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
  have hψ := h g ψ ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) hd)).trans hq)
    χ.primitiveCharacter_isPrimitive
  have he : ψ = 1 ↔ χ = 1 := by
    unfold ψ
    rw [← DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level,
      χ.changeLevel_primitiveCharacter]
  have herr (n : ℕ) (hn : X ≤ n) (hu : (n:ℝ) ≤ 2*X) :
      ‖windowCenteredTwist χ n - windowCenteredTwist ψ n‖ ≤ 2/log 2 * windowRemainder X := by
    have hc : windowCenteredTwist χ n - windowCenteredTwist ψ n =
        mangoldtTwist χ n - mangoldtTwist ψ n := by
      by_cases hh : χ = 1 <;> simp only [windowCenteredTwist,he,hh,ite_true,ite_false] <;> ring
    rw [hc]
    have hlog := (window_endpoint_scales hx hn hu).2.1
    have h1 : 1 ≤ X^(1/3:ℝ) := one_le_rpow (by linarith) (by norm_num)
    refine (mangoldt_primitive_error χ (Nat.cast_pos.mp (hX.trans_le hn))).trans ?_
    have hl : log q ≤ log X := log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) hq
    calc
      _ ≤ log X * (2*log X) / log 2 := div_le_div_of_nonneg_right
        (mul_le_mul hl hlog (log_natCast_nonneg _) (by linarith)) h2.le
      _ = 2/log 2 * (1 * log X^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
        (by positivity)
  refine window_cost_transfer (B := 4/log 2) hX _ _ hψ ?_
  intro n hn
  obtain ⟨h₁,h₂⟩ := g.endpoints hn
  have h₃ : (n:ℝ) ≤ ((n+H:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right n H
  have hh := (norm_sub_le (windowCenteredTwist χ (n+H) - windowCenteredTwist ψ (n+H))
    (windowCenteredTwist χ n - windowCenteredTwist ψ n)).trans
      (add_le_add (herr (n+H) (h₁.trans h₃) h₂) (herr n h₁ (h₃.trans h₂)))
  rw [show windowCenteredTwist χ (n+H) - windowCenteredTwist ψ (n+H) -
    (windowCenteredTwist χ n - windowCenteredTwist ψ n) =
    windowCenteredTwist χ (n+H) - windowCenteredTwist χ n -
    (windowCenteredTwist ψ (n+H) - windowCenteredTwist ψ n) by ring] at hh
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh le_rfl).trans_eq (by ring))

/-- Average over the characters first. The square of the totient
introduced by orthogonality cancels exactly. -/
theorem window_residue_energy_grh (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ} {l r H : ℕ}, PrimeWindowGrid X l r H →
      ∀ q a : ℕ, (q:ℝ) ≤ X → a < q → a.Coprime q →
        (∑ n ∈ Ioc l r, |endpointResidue (n+H) q a - endpointResidue n q a -
          (H:ℝ)/q.totient|^2) ≤ C * windowCost X l r H := by
  obtain ⟨C,hC,h⟩ := window_all_mangoldt_grh hg
  refine ⟨C,hC,?_⟩
  intro X l r H g q a hq ha hc
  have hq₀ : 0 < q := (Nat.zero_le a).trans_lt ha
  let : NeZero q := ⟨hq₀.ne'⟩
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₀)
  let M := (univ : Finset (DirichletCharacter ℂ q))
  have hcard : M.card = q.totient := by
    rw [show M = univ from rfl,card_univ,← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  let f := fun (n : ℕ) (χ : DirichletCharacter ℂ q) =>
    windowCenteredTwist χ (n+H) - windowCenteredTwist χ n
  let e := fun n => endpointResidue (n+H) q a - endpointResidue n q a - (H:ℝ)/q.totient
  have hcauchy (n : ℕ) : (q.totient:ℝ) * |e n|^2 ≤ ∑ χ ∈ M, ‖f n χ‖^2 := by
    have hid : ∑ χ ∈ M, χ (a : ZMod q)⁻¹ * f n χ =
        (q.totient:ℂ) * (e n:ℂ) := by
      have hel (χ : DirichletCharacter ℂ q) :
          χ (a : ZMod q)⁻¹ * f n χ = χ (a : ZMod q)⁻¹ * windowCenteredTwist χ (n+H) -
            χ (a : ZMod q)⁻¹ * windowCenteredTwist χ n := mul_sub _ _ _
      simp_rw [hel]
      have hsum (m : ℕ) : ∑ χ ∈ M, χ (a : ZMod q)⁻¹ * windowCenteredTwist χ m =
          (q.totient:ℂ)*(endpointResidue m q a:ℂ) - m := by
        refine Eq.trans ?_ (mangoldt_class_identity a m ha hc)
        refine sum_congr rfl fun χ _ => ?_
        by_cases ht : χ = 1 <;> simp only [windowCenteredTwist,ht,ite_true,ite_false]
      unfold e
      rw [sum_sub_distrib,hsum,hsum]
      have hφ : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq₀).ne'
      push_cast
      field_simp
      ring
    have hb : (q.totient:ℝ) * |e n| ≤ ∑ χ ∈ M, ‖f n χ‖ := by
      have ht := norm_sum_le M (fun χ => χ (a : ZMod q)⁻¹ * f n χ)
      rw [hid,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at ht
      refine ht.trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    have ht := (pow_le_pow_left₀ (by positivity) hb 2).trans
      (sq_sum_le_card_mul_sum_sq (s := M) (f := fun χ => ‖f n χ‖))
    rw [hcard,mul_pow,sq (q.totient:ℝ),mul_assoc] at ht
    exact (mul_le_mul_iff_right₀ hp).mp ht
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_sum]
  refine (sum_le_sum fun n (_ : n ∈ Ioc l r) => hcauchy n).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun χ (_ : χ ∈ M) => h g χ hq).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,hcard]

theorem window_prime_energy_grh (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ} {l r H : ℕ}, PrimeWindowGrid X l r H →
      ∀ q a : ℕ, (q:ℝ) ≤ X → a < q → a.Coprime q →
        (∑ n ∈ Ioc l r, |windowTheta q a n H - (H:ℝ)/q.totient|^2) ≤
          C * windowCost X l r H := by
  obtain ⟨C,hC,h⟩ := window_residue_energy_grh hg
  refine ⟨2*C+32,by positivity,?_⟩
  intro X l r H g q a hq ha hc
  let E := fun n => endpointResidue (n+H) q a - endpointResidue n q a
  have hs (n : ℕ) : |windowTheta q a n H - (H:ℝ)/q.totient|^2 ≤
      2*|E n - (H:ℝ)/q.totient|^2 + 2*|E n - windowTheta q a n H|^2 := by
    simp only [sq_abs]
    nlinarith only [sq_nonneg ((E n - (H:ℝ)/q.totient)+(E n - windowTheta q a n H))]
  refine (sum_le_sum fun n (_ : n ∈ Ioc l r) => hs n).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold E
  linarith only [h g q a hq ha hc,window_prime_power_mean_square g.large l r H q a g.ordered g.upper]

end PrimeShifts
