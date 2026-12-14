module
public import DensityOneLowerAssembly
@[expose] public section
namespace PrimeShifts
open Finset

/-- Finite version of the cancellation step (A.8). The inputs are the
coefficient recurrence, the norm estimates and the final-term tail; no
arithmetic moment or existence of the test functions is assumed proved. -/
theorem moment_cancellation_aggregate (K : ℕ) (a b x u v : ℕ → ℝ)
    (lam ε δ : ℝ)
    (ha : ∀ j ≤ K, 0 ≤ a j) (hx : ∀ j ≤ K, 0 ≤ x j)
    (hv : ∀ j ≤ K, 0 ≤ v j)
    (hlam : 0 ≤ lam) (hε : 0 ≤ ε) 
    (hnorm : ∀ j ≤ K, x j / 2 ≤ u j)
    (hcoeff : ∀ j ≤ K, b j ≤ lam * a j)
    (hcancellation : ∀ j < K, v j ≤ ε * x j)
    (hterminal : v K ≤ x K)
    (htail : a K * x K ≤ δ * ∑ j ∈ range (K+1), a j * x j) :
    let H := ∑ j ∈ range (K+1), a j * x j
    H / 2 ≤ ∑ j ∈ range (K+1), a j * u j ∧
    (∑ j ∈ range (K+1), b j * v j) ≤ lam * (ε+δ) * H := by
  classical
  dsimp only
  have hH : 0 ≤ ∑ j ∈ range (K+1), a j * x j := by
    apply sum_nonneg
    intro j hj
    have hj' : j ≤ K := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    exact mul_nonneg (ha j hj') (hx j hj')
  constructor
  · rw [Finset.sum_div]
    apply sum_le_sum
    intro j hj
    have hj' : j ≤ K := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    have hh := mul_le_mul_of_nonneg_left (hnorm j hj') (ha j hj')
    linarith
  · rw [Finset.sum_range_succ]
    have hs : (∑ j ∈ range K, b j * v j) ≤
        lam * ε * ∑ j ∈ range K, a j * x j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hjlt : j < K := mem_range.mp hj
      have hjle : j ≤ K := Nat.le_of_lt hjlt
      have h1 := mul_le_mul_of_nonneg_right (hcoeff j hjle) (hv j hjle)
      have h2 := mul_le_mul_of_nonneg_left (hcancellation j hjlt)
        (mul_nonneg hlam (ha j hjle))
      nlinarith
    have ht : b K * v K ≤ lam * (a K * x K) := by
      have h1 := mul_le_mul_of_nonneg_right (hcoeff K le_rfl) (hv K le_rfl)
      have h2 := mul_le_mul_of_nonneg_left hterminal (mul_nonneg hlam (ha K le_rfl))
      nlinarith
    have hpart : (∑ j ∈ range K, a j * x j) ≤ ∑ j ∈ range (K+1), a j * x j := by
      rw [Finset.sum_range_succ]
      have := mul_nonneg (ha K le_rfl) (hx K le_rfl)
      linarith
    have hp := mul_le_mul_of_nonneg_left hpart (mul_nonneg hlam hε)
    have hq := mul_le_mul_of_nonneg_left htail hlam
    nlinarith

/-- Feed the finite cancellation estimate directly to the missed-mass
consumer, given the separately established arithmetic moment estimates. -/
theorem cancellation_implies_zero_hit_mass {ι : Type*} (S : Finset ι)
    (w z : ι → ℝ) (hits : ι → ℕ) (K : ℕ) (a b x u v : ℕ → ℝ)
    (lam ε δ err fourth gap : ℝ)
    (ha : ∀ j ≤ K, 0 ≤ a j) (hx : ∀ j ≤ K, 0 ≤ x j)
    (hv : ∀ j ≤ K, 0 ≤ v j) (hlam : 0 ≤ lam) (hε : 0 ≤ ε)
    (hnorm : ∀ j ≤ K, x j / 2 ≤ u j)
    (hcoeff : ∀ j ≤ K, b j ≤ lam * a j)
    (hcancellation : ∀ j < K, v j ≤ ε * x j) (hterminal : v K ≤ x K)
    (htail : a K * x K ≤ δ * ∑ j ∈ range (K+1), a j * x j)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hgap : 0 ≤ gap) (hfourth : 0 < fourth)
    (hsecond : (∑ j ∈ range (K+1), a j * u j) - err ≤
      ∑ i ∈ S, w i * (z i)^2)
    (hmixed : (∑ i ∈ S, w i * (hits i : ℝ) * (z i)^2) ≤
      ∑ j ∈ range (K+1), b j * v j)
    (h4 : (∑ i ∈ S, w i * (z i)^4) ≤ fourth)
    (hsize : gap ≤ (∑ j ∈ range (K+1), a j * x j)/2 -
      lam * (ε+δ) * (∑ j ∈ range (K+1), a j * x j) - err) :
    gap^2 / fourth ≤ ∑ i ∈ S.filter (fun i => hits i = 0), w i := by
  obtain ⟨hlower,hupper⟩ := moment_cancellation_aggregate K a b x u v lam ε δ
    ha hx hv hlam hε hnorm hcoeff hcancellation hterminal htail
  apply weighted_zero_hits_of_moments S w z hits gap fourth hw hgap hfourth ?_ h4
  linarith

#print axioms moment_cancellation_aggregate
#print axioms cancellation_implies_zero_hit_mass
end PrimeShifts
