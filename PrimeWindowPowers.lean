module
public import PrimeWindowIntegral
public import PrimeWindowCost
public import DistributionEndpointBridge

@[expose] public section

/-! # Removing prime powers after summing over starts -/

namespace PrimeShifts
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

noncomputable def windowTheta (w a n H : ℕ) : ℝ :=
  ∑ j ∈ ((Ioc n (n+H)).filter (fun j => j % w = a)).filter Nat.Prime, Real.log j

private noncomputable def windowPower (n H : ℕ) : ℝ :=
  ∑ j ∈ (Ioc n (n+H)).filter (fun j => ¬j.Prime), vonMangoldt j

theorem window_prime_discrepancy_le (q a n H : ℕ) :
    |(endpointResidue (n+H) q a - endpointResidue n q a) - windowTheta q a n H| ≤
      ∑ j ∈ (Ioc n (n+H)).filter (fun j => ¬j.Prime), vonMangoldt j := by
  rw [← residue_interval_eq_endpoint_sub _ _ q a (Nat.le_add_right n H)]
  let S := (Ioc n (n+H)).filter (fun j => j % q = a)
  have he (U : Finset ℕ) : (∑ j ∈ U, vonMangoldt j) -
      (∑ j ∈ U.filter Nat.Prime, Real.log j) =
      ∑ j ∈ U.filter (fun j => ¬ j.Prime), vonMangoldt j := by
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hp : j.Prime
    · simp [hp,vonMangoldt_apply_prime hp]
    · simp [hp]
  unfold windowTheta
  rw [he S,abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    (fun _ _ _ => vonMangoldt_nonneg)

private theorem window_power_total {X : ℝ} (hx : 8 ≤ X) (l r H : ℕ) (hl : l ≤ r)
    (hu : ((r+H:ℕ):ℝ) ≤ 2*X) :
    (∑ n ∈ Ioc l r, windowPower n H) ≤ H * (8*√X*Real.log X) := by
  let f := fun j : ℕ => if ¬j.Prime then vonMangoldt j else 0
  let F := fun n : ℕ => ∑ j ∈ Ioc 0 (min n (r+H)), f j
  have hx₀ : 0 < X := by linarith
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hF (n : ℕ) : 0 ≤ F n ∧ F n ≤ 8*√X*Real.log X := by
    unfold F f
    rw [← sum_filter]
    refine ⟨sum_nonneg (fun _ _ => vonMangoldt_nonneg),?_⟩
    calc
      _ ≤ Chebyshev.psi (2*X) - Chebyshev.theta (2*X) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
          (Ioc_subset_Ioc le_rfl ((min_le_right _ _).trans (Nat.le_floor hu))))
          (fun _ _ _ => vonMangoldt_nonneg)
      _ ≤ 2*√(2*X)*Real.log (2*X) := Chebyshev.psi_sub_theta_le (by linarith)
      _ ≤ 2*(2*√X)*(2*Real.log X) := by
        have hs : √(2*X) ≤ 2*√X :=
          sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt hx₀.le]; linarith⟩
        have hh : Real.log (2*X) ≤ 2*Real.log X := by
          rw [Real.log_mul (by norm_num) hx₀.ne']
          linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ X)]
        exact mul_le_mul (by gcongr) hh (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) (window_primitive_sum_le F hF l r H hl)
  refine sum_congr rfl fun n hn => ?_
  have he := sum_Ioc_consecutive f (Nat.zero_le n) (Nat.le_add_right n H)
  have hn' := (mem_Ioc.mp hn).2
  unfold F
  rw [min_eq_left (by omega : n+H ≤ r+H),min_eq_left (by omega : n ≤ r+H),← he,
    add_sub_cancel_left]
  unfold windowPower f
  rw [sum_filter]

/-- The total squared correction is uniform even in a single residue
class. The proof counts each higher power at most H times. -/
theorem window_prime_power_mean_square {X : ℝ} (hx : 8 ≤ X) (l r H q a : ℕ)
    (hl : l ≤ r) (hu : ((r+H:ℕ):ℝ) ≤ 2*X) :
    (∑ n ∈ Ioc l r, |(endpointResidue (n+H) q a - endpointResidue n q a) -
      windowTheta q a n H|^2) ≤ 16 * windowCost X l r H := by
  have hx₀ : 0 < X := by linarith
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hmax (n : ℕ) (hn : n ∈ Ioc l r) : windowPower n H ≤ H * (2 * Real.log X) := by
    let S := (Ioc n (n+H)).filter (fun j => ¬ j.Prime)
    have he : (S.card:ℝ) ≤ H := by
      exact_mod_cast (card_filter_le (Ioc n (n+H)) (fun j => ¬j.Prime)).trans
        (by rw [Nat.card_Ioc]; omega)
    refine le_trans (b := ∑ _ ∈ S, 2*Real.log X) ?_ ?_
    · refine sum_le_sum fun j hj => vonMangoldt_le_log.trans ?_
      obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp (mem_filter.mp hj).1
      have hjp : 0 < (j:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hj₁)
      have hj' : (j:ℝ) ≤ 2*X :=
        (Nat.cast_le.mpr (hj₂.trans (Nat.add_le_add_right (mem_Ioc.mp hn).2 _))).trans hu
      refine (Real.log_le_log hjp hj').trans ?_
      rw [Real.log_mul (by norm_num) hx₀.ne']
      linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ X)]
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  have hs := window_power_total hx l r H hl hu
  refine le_trans (b := ∑ n ∈ Ioc l r, (H * (2 * Real.log X)) * windowPower n H) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    have h := window_prime_discrepancy_le q a n H
    rw [sq]
    exact mul_le_mul (h.trans (hmax n hn)) h (abs_nonneg _) (by positivity)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  have hpow : √X ≤ windowHeight X := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1:ℝ)/2 ≤ 2/3)
  have hcost := window_cost_zero_le X l r H
  linarith only [hcost, mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ (H:ℝ)^2 * Real.log X^2 by positivity)]

end PrimeShifts
