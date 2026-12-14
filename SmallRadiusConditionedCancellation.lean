module
public import SmallRadiusClassLower
public import MomentMarkedTerminal
public import MomentCancellation
public import MomentContraction
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set Filter
open scoped ContDiff Topology

/-- The marked main term contracts on each fixed conditioned class; unlike
the class-averaged bound, the coefficients are exactly binomial. -/
theorem conditioned_marked_main_cancellation (M : ℕ) (hM : 0 < M)
    (g χ G : ℝ → ℝ) (Λ B ρ : ℝ) (hΛ : 0 < Λ) (hB : 0 ≤ B)
    (hg : ∀ u, 0 ≤ g u) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgzero : ∀ u, u < 0 → g u = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|)
    (J : Finset ℤ) (L C : ℝ) (hL : 0 < L) (hC : 0 ≤ C)
    (hsize : (J.card : ℝ) *
      (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C)
    (hbudget : 4*C ≤ Λ) :
    let w := fun u : ℝ => (M:ℝ) / Real.sqrt Λ * g ((M:ℝ)*u)
    let energy := ∫ x : ℝ in Ioi 0, (deriv G x)^2
    let delta := ((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2
    (∑ j ∈ range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
      ((J.card.choose (j+1):ℕ):ℝ) *
      (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)) ≤
      energy * (C * (delta + (1/2:ℝ)^(M/2)) * conditionedClassMass M J L Λ) := by
  classical
  let d : ℝ := (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)
  let a : ℕ → ℝ := fun j => (J.card.choose j:ℝ) * d^j
  let x : ℕ → ℝ := fun j => ((M:ℝ)/Λ)^j
  let delta : ℝ := ((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2
  let v : ℕ → ℝ := fun j => (if j < M then delta else 1) * x j
  let b : ℕ → ℝ := fun j => (j+1:ℝ) * a (j+1)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have ha (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  have hx (j : ℕ) : 0 ≤ x j := pow_nonneg (div_nonneg hMpos.le hΛ.le) _
  have hdelta : 0 ≤ delta := sq_nonneg _
  have hrec (j : ℕ) : ((j+1:ℕ):ℝ) * a (j+1) ≤ ((J.card:ℝ)*d) * a j := by
    have hh := moment_coefficient_recurrence (Finset.univ : Finset Unit) (fun _ => (1:ℝ))
      (fun _ => J.card) J.card j d (by intros; positivity) hd (by intros; rfl)
    simpa [a, mul_comm] using hh
  have hb (j : ℕ) : b j ≤ C * a j := by
    have hh := mul_le_mul_of_nonneg_right hsize (ha j)
    simpa [b, Nat.cast_add, Nat.cast_one] using (hrec j).trans hh
  have htail : a M*x M ≤ (1/2:ℝ)^(M/2) * ∑ j ∈ range (M+1), a j*x j := by
    apply moment_terminal_geometric_tail M a x (fun j _ => ha j) (fun j _ => hx j)
    intro j hj hjM
    exact moment_recurrence_half_contraction M j a ((J.card:ℝ)*d) Λ (ha j) hΛ
      (by dsimp [d] at *; linarith) hj (hrec j)
  have hagg := moment_cancellation_aggregate M a b x x v C delta ((1/2:ℝ)^(M/2))
    (fun j _ => ha j) (fun j _ => hx j)
    (fun j _ => mul_nonneg (by split_ifs <;> positivity) (hx j))
    hC hdelta (fun j _ => by have := hx j; linarith) (fun j _ => hb j)
    (fun j hj => by simp [v, hj]) (by simp [v]) htail
  let energy : ℝ := ∫ x : ℝ in Ioi 0, (deriv G x)^2
  have henergy : 0 ≤ energy := integral_nonneg fun z => sq_nonneg _
  have hsum : (∑ j ∈ range (M+1), (j+1:ℝ) *
      markedSquareCoefficient M j (fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u)) χ G * a (j+1)) ≤
      energy * ∑ j ∈ range (M+1), b j*v j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjM : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hc : markedSquareCoefficient M j (fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u)) χ G ≤
        energy * (if j < M then delta else 1) * x j := by
      by_cases h : j < M
      · have hh := marked_square_coefficient_deletion_bound M j h g χ G (M:ℝ) Λ B hMpos hΛ hB
          hg hgs hgc hgzero hχ hχbound hmass hsquare hlip
        simpa only [ite_eq_left h, ← mul_assoc] using hh
      · have heq : j = M := Nat.le_antisymm hjM (Nat.le_of_not_gt h)
        subst j
        have hh := marked_square_coefficient_terminal_bound M g χ G (M:ℝ) Λ ρ hMpos hΛ hgs hgc hmass hsquare hχ hχbound hcut
        simpa using hh
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (ha (j+1))
    dsimp [b,v] at *
    nlinarith
  have hh := hsum.trans (mul_le_mul_of_nonneg_left hagg.2 henergy)
  change _ ≤ energy * (C * (delta + (1/2:ℝ)^(M/2)) * conditionedClassMass M J L Λ)
  unfold conditionedClassMass
  simpa only [a,x,d,mul_assoc] using hh

#print axioms conditioned_marked_main_cancellation
end PrimeShifts
