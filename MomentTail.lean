module
public import MomentCancellation
@[expose] public section
namespace PrimeShifts
open Finset

/-- A geometric recurrence can be iterated over a finite interval. -/
theorem moment_geometric_interval (u : ℕ → ℝ) (n r : ℕ)
    (hrec : ∀ j, n ≤ j → j < n+r → u (j+1) ≤ u j / 2) :
    u (n+r) ≤ (1/2:ℝ)^r * u n := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (fun j hj hlt => hrec j hj (by omega))
    have hstep := hrec (n+r) (by omega) (by omega)
    rw [show n+(r+1) = (n+r)+1 by omega]
    rw [pow_succ]
    nlinarith

/-- The terminal coefficient is exponentially small relative to the total
mass, using only nonnegativity and the last floor(K/2) recurrence steps. -/
theorem moment_terminal_geometric_tail (K : ℕ) (a x : ℕ → ℝ)
    (ha : ∀ j ≤ K, 0 ≤ a j) (hx : ∀ j ≤ K, 0 ≤ x j)
    (hrec : ∀ j, K - K/2 ≤ j → j < K →
      a (j+1) * x (j+1) ≤ (a j * x j) / 2) :
    a K * x K ≤ (1/2:ℝ)^(K/2) * ∑ j ∈ range (K+1), a j * x j := by
  classical
  let n := K-K/2
  have hn : n + K/2 = K := by dsimp [n]; omega
  have hdec := moment_geometric_interval (fun j => a j * x j) n (K/2) (by
    intro j hj hlt
    apply hrec j hj
    omega)
  rw [hn] at hdec
  have hnle : n ≤ K := by dsimp [n]; omega
  have hsum : a n * x n ≤ ∑ j ∈ range (K+1), a j * x j := by
    apply Finset.single_le_sum (f := fun j : ℕ => a j * x j)
      (s := range (K+1)) (a := n) ?_ (mem_range.mpr (by omega))
    intro j hj
    have hj' : j ≤ K := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    exact mul_nonneg (ha j hj') (hx j hj')
  exact hdec.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- The cancellation aggregation with the paper's terminal geometric tail
proved from the coefficient recurrence, rather than assumed separately. -/
theorem moment_cancellation_from_recurrence (K : ℕ) (a b x u v : ℕ → ℝ)
    (lam ε : ℝ) (ha : ∀ j ≤ K, 0 ≤ a j) (hx : ∀ j ≤ K, 0 ≤ x j)
    (hv : ∀ j ≤ K, 0 ≤ v j) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (hnorm : ∀ j ≤ K, x j / 2 ≤ u j)
    (hcoeff : ∀ j ≤ K, b j ≤ lam * a j)
    (hcancellation : ∀ j < K, v j ≤ ε * x j)
    (hterminal : v K ≤ x K)
    (hrec : ∀ j, K - K/2 ≤ j → j < K →
      a (j+1) * x (j+1) ≤ (a j * x j) / 2) :
    let H := ∑ j ∈ range (K+1), a j * x j
    H / 2 ≤ ∑ j ∈ range (K+1), a j * u j ∧
    (∑ j ∈ range (K+1), b j * v j) ≤ lam * (ε+(1/2:ℝ)^(K/2)) * H := by
  exact moment_cancellation_aggregate K a b x u v lam ε ((1/2:ℝ)^(K/2))
    ha hx hv hlam hε hnorm hcoeff hcancellation hterminal
    (moment_terminal_geometric_tail K a x ha hx hrec)

#print axioms moment_cancellation_from_recurrence
#print axioms moment_geometric_interval
#print axioms moment_terminal_geometric_tail
end PrimeShifts
