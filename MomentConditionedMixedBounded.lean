module
public import MomentConditionedMarkedScale
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The selected-list size controls the total conditioned off-diagonal
error, retaining the extra marker density factor. -/
theorem conditioned_marked_offdiagonal_bounded
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ)) (a : ℤ)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (b : ℕ),
      Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) →
      1 ≤ D → (D : ℝ) ≤ L^2 →
      (∀ p ∈ Q, (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+k)) N, |markedPairTest M j k w χ G L d| ≤ B) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let T := (boundedCorrelationTuples ((1+1)+(j+k)) N).filter (fun d => ∀ i, (d i).Coprime W)
      let R := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |∑ p ∈ Q, divisorCorrelation (P.filter (fun n => n%W=b)) T
          (markedPairShift j k a p) (markedPairTest M j k w χ G L) / (Y/(Nat.totient W:ℝ))| ≤
      (J.card:ℝ)^(j+k) * (B * (∑ q ∈ R, ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y/(Nat.totient W:ℝ))) +
      ε * d * ∑ t ∈ Finset.range (j+k+1), (4*(J.card:ℝ)*d)^t := by
  classical
  intro ε hε
  have hsum := conditioned_marked_offdiagonal_sum M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs ε hε
  filter_upwards [hsum,eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro J Q a D N P Y B b hQ hdim hD hDle hshift hN hY hB hbound hP
  dsimp only
  intro hb hbc
  let W := primorial (smallRadiusCutoff L)
  let R := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  let A : ℝ := B * (∑ q ∈ R, ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) *
    maxReducedProgressionError P Y (q*W)) / (Y/(Nat.totient W:ℝ))
  have hW : 0 < W := primorial_pos _
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hA : 0 ≤ A := by
    dsimp [A]
    apply div_nonneg (mul_nonneg hB ?_) (div_nonneg hY.le hφ.le)
    apply Finset.sum_nonneg
    intro q hq
    exact mul_nonneg (by positivity) (maxReducedProgressionError_nonneg P Y _)
  have hcard : (Q.card:ℝ) ≤ (J.card:ℝ)^(j+k) := by
    exact_mod_cast subsetPairs_fixed_dimensions_card_le J Q j k hQ (fun p hp => ⟨(hdim p hp).1,(hdim p hp).2.1⟩)
  have hscale := conditioned_marked_scale_sum L W a J Q j k hLpos hW hQ
    (fun p hp => ⟨(hdim p hp).1,(hdim p hp).2.1,(hdim p hp).2.2.1,(hdim p hp).2.2.2.1⟩)
  have hraw := hL Q a D N P Y B b hdim hD hDle hshift hN hY hB hbound hP hb hbc
  calc
    _ ≤ (Q.card:ℝ)*A + ε *
      (∑ p ∈ Q, ‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ)) *
        ((W:ℂ)/(Nat.totient W:ℂ))^(shiftValues (markedPairShift j k a p)).card‖) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hraw
      simpa only [A,R,W,mul_comm] using hraw
    _ ≤ (J.card:ℝ)^(j+k)*A + ε*(d*∑ t ∈ Finset.range (j+k+1), (4*(J.card:ℝ)*d)^t) :=
      add_le_add (mul_le_mul_of_nonneg_right hcard hA) (mul_le_mul_of_nonneg_left hscale hε.le)
    _ = _ := by dsimp [A,R,W,d]; ring

#print axioms conditioned_marked_offdiagonal_bounded
end PrimeShifts
