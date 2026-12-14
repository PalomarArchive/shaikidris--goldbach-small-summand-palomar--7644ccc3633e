module
public import Goldbach.ReducedModel

@[expose] public section

/-! # The surviving main coefficient for each reduced rational approximation -/

namespace Goldbach
open Finset Real
open ArithmeticFunction hiding log

/-- Uniform square-root dependence on the modulus is needed only for
complete periodic functions of sup norm at most one. -/
def PeriodicMangoldtBound (C : ℝ) : Prop :=
  ∀ h n q : ℕ, 0 < n → n ≤ h → 0 < q → q ≤ h →
    ∀ f : ℕ → ℂ, Function.Periodic f q → (∀ k, ‖f k‖ ≤ 1) →
      ‖(∑ j ∈ Ioc 0 n, (vonMangoldt j : ℂ) * f j) -
        (n : ℂ) / q.totient * ∑ j ∈ (range q).filter (fun j => j.Coprime q), f j‖ ≤
          C * √((q : ℝ)*h) * (1 + log h)^2

noncomputable def rationalPrefixCost (C : ℝ) (W : ℕ) : ℝ :=
  C*W + 2*W*((W:ℝ)/W.totient)

theorem rationalPrefixCost_pos {C : ℝ} (hc : 0 < C) {W : ℕ} (hw : 0 < W) :
    0 < rationalPrefixCost C W := by
  unfold rationalPrefixCost
  positivity

private theorem prefix_cost_combine {C : ℝ} (hc : 0 < C) {h W q m : ℕ}
    (hw : 0 < W) (hq : 0 < q) (hqh : q ≤ h) (hm : m ≤ W*q) :
    C * √((m:ℝ)*h) * (1+log h)^2 + 2*q*W*((W:ℝ)/W.totient) ≤
      rationalPrefixCost C W * √((q:ℝ)*h) * (1+log h)^2 := by
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast hq.trans_le hqh
  have hl := log_nonneg hh
  have hx : √((m:ℝ)*h) ≤ W*√((q:ℝ)*h) := calc
    _ ≤ √((W:ℝ)^2*((q:ℝ)*h)) := by
      apply sqrt_le_sqrt
      rw [← mul_assoc]
      have hu : m ≤ W ^ 2 * q :=
        hm.trans (Nat.mul_le_mul_right q (by nlinarith))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)
    _ = _ := by rw [sqrt_mul (by positivity),sqrt_sq (by positivity)]
  have hy : (q:ℝ) ≤ √((q:ℝ)*h) := calc
    _ = √((q:ℝ)^2) := (sqrt_sq (by positivity)).symm
    _ ≤ _ := by rw [sq]; gcongr
  have hz : (q:ℝ) ≤ √((q:ℝ)*h) * (1+log h)^2 :=
    hy.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
  calc
    _ ≤ C * (W*√((q:ℝ)*h)) * (1+log h)^2 +
        2*(√((q:ℝ)*h)*(1+log h)^2)*W*((W:ℝ)/W.totient) :=
      add_le_add (by gcongr)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz (by norm_num)) (by positivity)) (by positivity))
    _ = _ := by unfold rationalPrefixCost; ring

private theorem norm_sub_le_of_le_add {x y z : ℂ} {A B : ℝ}
    (hx : ‖x-z‖ ≤ A) (hy : ‖y-z‖ ≤ B) : ‖x-y‖ ≤ A+B := by
  simpa only [sub_sub_sub_cancel_right] using (norm_sub_le _ _).trans (add_le_add hx hy)

private theorem prefix_split {h w n : ℕ} (hn : n ≤ h) (f : ℕ → ℂ) (c : ℂ) :
    (∑ j ∈ Ioc 0 n, ((mangoldtModelError h w j:ℂ)*f j - c)) =
      (∑ j ∈ Ioc 0 n, (vonMangoldt j:ℂ)*f j) -
        (∑ j ∈ Ioc 0 n, reducedModel (primorial w) j*f j) - n*c := by
  rw [sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,← sum_sub_distrib]
  refine congrArg (· - (n:ℂ)*c) (sum_congr rfl ?_)
  intro j hj
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hj
  have hj' : 1 ≤ (j:ℤ) ∧ (j:ℤ) ≤ h := by omega
  simp only [mangoldtModelError,ite_eq_left hj',Int.toNat_natCast,Complex.ofReal_sub,
    reducedModel,sub_mul]
  split <;> simp

/-- One coefficient works for every prefix. For denominators dividing
the primorial the two complete main terms cancel. For every other
denominator the model has zero mean on the product period. -/
theorem rational_prefix {C : ℝ} (hc : 0 < C) (hp : PeriodicMangoldtBound C)
    {w h q a : ℕ} (hw : 4 ≤ w) (hW : primorial w ≤ h) (hq : 0 < q) (hqh : q ≤ h)
    (ha : a ≤ q) (hcop : a.Coprime q) :
    ∃ c : ℂ, (c = 0 ∨ (w ≤ q ∧ a < q ∧ ‖c‖^4*(q:ℝ)^3 ≤ (27:ℝ)^4)) ∧
      ∀ n ≤ h, ‖∑ j ∈ Ioc 0 n, ((mangoldtModelError h w j:ℂ)*rationalPhase q a j - c)‖ ≤
        rationalPrefixCost C (primorial w) * √((q:ℝ)*h) * (1+log h)^2 := by
  let W := primorial w
  let f (j : ℕ) := rationalPhase q a j
  have hw₀ : 0 < W := primorial_pos w
  have hf : Function.Periodic f q := rationalPhase_periodic hq hcop
  have hn (j : ℕ) : ‖f j‖ ≤ 1 := (rationalPhase_norm _ _ _).le
  have hadd (i j : ℕ) : f (i+j) = f i * f j := by
    unfold f
    rw [Nat.cast_add,rationalPhase_add]
  have hker : ∀ i, f i = 1 ↔ q ∣ i := rationalPhase_eq_one hq hcop
  have hcost := rationalPrefixCost_pos hc hw₀
  by_cases hd : q ∣ W
  · have hfW : Function.Periodic f W := by
      intro i
      rw [hadd,(hker W).mpr hd,mul_one]
    refine ⟨0, Or.inl rfl, ?_⟩
    intro n hnh
    by_cases hn₀ : n = 0
    · subst n
      simp only [Ioc_self,sum_empty,norm_zero]
      exact mul_nonneg (mul_nonneg hcost.le (sqrt_nonneg _)) (sq_nonneg _)
    have ht := hp h n W (Nat.pos_of_ne_zero hn₀) hnh hw₀ hW f hfW hn
    have hm := reducedModel_complete hw₀ hfW hn n
    rw [prefix_split hnh f, mul_zero, sub_zero]
    refine le_trans ?_ (prefix_cost_combine hc hw₀ hq hqh (m := W)
      (Nat.le_mul_of_pos_right _ hq))
    have hle : 2*(W:ℝ) ≤ 2*q*W := by
      have hq₀ : 1 ≤ (q:ℝ) := by exact_mod_cast hq
      nlinarith
    exact (norm_sub_le_of_le_add ht hm).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (by positivity)))
  let c : ℂ := (moebius q:ℂ)/q.totient
  refine ⟨c, ?_, ?_⟩
  · by_cases hm : moebius q = 0
    · left
      simp [c,hm]
    have hlarge := missing_denominator_large (w := w) hd hm
    have hne : a ≠ q := by
      rintro rfl
      unfold Nat.Coprime at hcop
      rw [Nat.gcd_self] at hcop
      omega
    exact Or.inr ⟨hlarge,lt_of_le_of_ne ha hne,rational_main_fourth hq⟩
  intro n hnh
  by_cases hn₀ : n = 0
  · subst n
    simp only [Ioc_self,sum_empty,norm_zero]
    exact mul_nonneg (mul_nonneg hcost.le (sqrt_nonneg _)) (sq_nonneg _)
  have ht := hp h n q (Nat.pos_of_ne_zero hn₀) hnh hq hqh f hf hn
  rw [rational_reduced_residue_sum hq f hadd hker,
    show (n:ℂ)/q.totient * (moebius q:ℂ) = n*c by unfold c; ring] at ht
  have hm := reducedModel_off hw₀ hq hd hf hn hadd hker n
  rw [Nat.cast_mul,← mul_assoc] at hm
  rw [prefix_split hnh f,sub_right_comm]
  exact (norm_sub_le _ _).trans ((add_le_add ht hm).trans
    (prefix_cost_combine hc hw₀ hq hqh (Nat.le_mul_of_pos_left _ hw₀)))

end Goldbach
